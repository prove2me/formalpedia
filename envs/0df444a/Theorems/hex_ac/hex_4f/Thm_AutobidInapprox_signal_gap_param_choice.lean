-- Prove2me | Theorems.hex_ac.hex_4f.Thm_AutobidInapprox_signal_gap_param_choice
-- name    : AutobidInapprox.signal_gap_param_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:27:29.428541+00:00
-- url     : https://prove2.me/theorems/ac4f99c7-4faa-5848-8036-78d627f4297f
-- title:
--   Parameter choice concluding Theorems 3.17 and 3.19: gaps $1/(\gamma+\varepsilon')$ and $2/(1+\gamma+\varepsilon')$
-- statement:
--   This is the concluding step ("and the claim follows") of the proofs of Theorems 3.17 and 3.19, under reserve prices set to $\gamma$-approximate signals.
--
--   Let $0\le\gamma\le1$ and $\varepsilon'>0$. Then there exist reduction parameters $\varepsilon,\delta$ with $0<\varepsilon<1$ and $\delta>0$ such that
--
--   1. (revenue, Theorem 3.17) $\quad 3\delta+\gamma(1-\delta)\le\gamma+\varepsilon'$, and
--   2. (welfare, Theorem 3.19) $\quad 2\bigl(3\delta+\gamma+1+\varepsilon\bigr)\le(2-\varepsilon)(1+\gamma+\varepsilon')$.
--
--   Per edge of the label cover instance, completeness gives revenue at least $1$ and welfare at least $2-\varepsilon$. Soundness gives revenue at most $3\delta+\gamma(1-\delta)$ and welfare at most $3\delta+\gamma+1+\varepsilon$ (see `label_cover_soundness_arith` and `label_cover_welfare_soundness_arith`). The two inequalities therefore say that the completeness-to-soundness ratios are at least
--   $$\frac{1}{\gamma+\varepsilon'}\qquad\text{and}\qquad\frac{2}{1+\gamma+\varepsilon'},$$
--   which are the inapproximability factors claimed by Theorems 3.17 and 3.19.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proofs of Theorem 3.17 (p. 30, Revenue <= 3delta|E| + gamma(1-delta)|E| vs Revenue >= |E|) and Theorem 3.19 (p. 31, LWel >= (2-eps)|E| vs LWel <= O(delta)|E| + gamma|E| + (1+eps)|E|), 'and the claim follows'

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace AutobidInapprox

/-- **Final parameter choice in Theorems 3.17 and 3.19** (arXiv:2602.09110v1, pp. 30–31). For
`0 ≤ γ ≤ 1` and any target slack `ε' > 0` there are `ε, δ > 0` such that the soundness bounds
`3δ + γ(1−δ)` (revenue, against completeness `1`) and `3δ + γ + 1 + ε` (welfare, against
completeness `2 − ε`) yield the gaps `1/(γ+ε')` and `2/(1+γ+ε')`. -/
theorem signal_gap_param_choice (γ ε' : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε' : 0 < ε') :
    ∃ ε δ : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < δ ∧
      3 * δ + γ * (1 - δ) ≤ γ + ε' ∧
      2 * (3 * δ + γ + (1 + ε)) ≤ (2 - ε) * (1 + γ + ε') := by sorry

end AutobidInapprox
