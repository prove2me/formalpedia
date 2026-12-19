-- Prove2me | Theorems.hex_c3.hex_b5.Thm_AutobidInapprox_poa_two_minus_inv_cap_tight
-- name    : AutobidInapprox.poa_two_minus_inv_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:24:36.747116+00:00
-- url     : https://prove2.me/theorems/c3b5c26b-1e36-5a3a-961a-575d15401aaf
-- title:
--   The price-of-anarchy bound $2-1/M$ is tight for every cap $M\ge1$
-- statement:
--   For every multiplier cap $M\ge1$ there is a plain instance with two autobidders and two items, with no reserve prices and with nonnegative values
--
--   $$
--   v=\begin{pmatrix} 1/M & 1-1/M\\ 1 & 0\end{pmatrix}\qquad(\text{rows: autobidders, columns: items}),
--   $$
--
--   that has an autobidding equilibrium $(m,x)$ (Definition 2.1) with
--
--   $$
--   \mathrm{Wel}(x)=1\qquad\text{and}\qquad\sup_{x^*}\mathrm{Wel}(x^*)=2-\frac1M .
--   $$
--
--   In this equilibrium the first autobidder uses multiplier $M$ and the second uses multiplier $1$, and the first autobidder wins both items.
--
--   This shows that the cap-dependent price-of-anarchy bound $\mathrm{OPT}\le(2-1/M)\,\mathrm{Wel}(x)$ is attained for every $M\ge1$. The upper bound $2-1/M$ is therefore the exact worst case for exact equilibria with cap $M$. Letting $M\to\infty$ recovers the tightness of the factor $2$ in Proposition 2.6, and $M=1$ gives price of anarchy $1$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), price of anarchy (2) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The cap-dependent bound `2 − 1/M` on the price of anarchy is tight** (Definition 2.1 and the
price of anarchy (2), arXiv:2602.09110v1, pp. 8-9; cf. Proposition 2.6). For every cap `M ≥ 1` there
is a plain instance with two autobidders and two items, nonnegative values and multiplier cap `M`,
having an autobidding equilibrium of welfare `1` while the optimal welfare is `2 − 1/M`. -/
theorem poa_two_minus_inv_cap_tight (M : ℝ) (hM : 1 ≤ M) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsEquilibrium m x ∧ I.welfare x = 1 ∧
      I.optAllocWelfare = 2 - 1 / M := by
  sorry
end AutobidInapprox
