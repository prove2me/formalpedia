-- Prove2me | Theorems.hex_8a.hex_00.Thm_AutobidInapprox_seq_poa_two_tight
-- name    : AutobidInapprox.seq_poa_two_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:45:44.953347+00:00
-- url     : https://prove2.me/theorems/8a008c46-5b63-5101-a8e1-fa33327d0869
-- title:
--   The price of anarchy bound $2$ for second-price sequences is tight
-- statement:
--   [seq_poa_two](p2m:theorem/4ce4522c-c96f-5bdc-9781-99fdcfbc633a) extends Proposition 2.6 to the second-price sequences of Definition 4.1:
--
--   $$\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)\le2\cdot\frac1T\sum_t\mathrm{LWel}(\boldsymbol x^{(t)})+|N|\beta.$$
--
--   This lemma shows that the factor $2$ in that bound cannot be improved, even with exact time-average RoS constraints ($\beta=0$).
--
--   For every $\varepsilon\in(0,1]$ and every horizon $T\ge1$ there is an autobidding instance with the following properties:
--
--   1. two autobidders and two items, no reserve prices or signals, nonnegative values, and $M\ge1$;
--   2. a second-price sequence over $T$ rounds satisfying the $0$-approximate time-average RoS constraints;
--   3. the sequence has average welfare $1+\varepsilon$, while the optimal welfare is $2$.
--
--   The sequence repeats the equilibrium of [poa_two_tight](p2m:theorem/272d05ae-56de-5762-a3c4-b33efb87a138) in every round. As the proof of Theorem 4.5 notes, an autobidding equilibrium "in particular satisfies the preconditions of Definition 4.1" ([equilibrium_constant_seq](p2m:theorem/05102d25-6b88-5e30-b7d9-1fdc6bf6aadb)).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1: tightness remark (p. 5), Proposition 2.6 (p. 9), Definition 4.1 (pp. 18-19), and proof of Theorem 4.5 (p. 33)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
noncomputable section
open Classical

namespace AutobidInapprox
/-- **The sequence price of anarchy bound 2 is tight** (arXiv:2602.09110v1: Proposition 2.6 and
the tightness remark on p. 5, transported to Definition 4.1 through the proof of Theorem 4.5, p. 33:
an autobidding equilibrium "in particular satisfies the preconditions of Definition 4.1"). For every
`ε ∈ (0, 1]` and every horizon `T ≥ 1` there is a plain instance with two autobidders and two items
and a second-price sequence satisfying the exact (`β = 0`) time-average RoS constraints whose
average welfare is `1 + ε`, while the optimal welfare is `2`. -/
theorem seq_poa_two_tight (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧ I.seqWelfare T x = 1 + ε ∧
      I.optAllocWelfare = 2 := by
  sorry
end AutobidInapprox
