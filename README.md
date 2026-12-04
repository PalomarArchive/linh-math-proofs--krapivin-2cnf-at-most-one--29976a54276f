# Every 2-CNF Encoding of AtMostOne Has at Least $2n + 4\sqrt{n} - o(\sqrt{n})$ Clauses

**Author:** Linh V. H. Le · [Read the paper (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

We prove the Section 6 conjecture of Krapivin, Przybocki, and Subercaseaux (SAT 2026, `arXiv:2603.28954`, settling the 2-CNF vs. CNF separation raised by Kučera, Savický, and Vorel, TCS 2019): every 2-CNF encoding of $\mathsf{AtMostOne}(x_1, \dots, x_n)$ requires at least $2n + 4\sqrt{n} - o(\sqrt{n})$ clauses (and in fact $2n + 4\sqrt{n} - \ln n - O(1)$), matching Chen's product encoding. Using only coordinatewise majority closure of 2-CNF models, deleting the $w = |I(a)|$ inputs that force the least-forced auxiliary literal $a$ removes at least $2w + 2$ clauses, while majority closure produces $w$ pairwise disjoint forcing sets of size $\ge w$, giving $w^2 \le n$ and the $4\sqrt{n}$ lower bound by induction.

## Build and Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
tectonic NOTE.tex
lake exe cache get
lake build
lake env leanchecker
python3 scripts/verify_amo.py
```

All Lean modules compile with zero `sorry`s outside the challenge statement placeholder in `Challenge.lean` and depend only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
