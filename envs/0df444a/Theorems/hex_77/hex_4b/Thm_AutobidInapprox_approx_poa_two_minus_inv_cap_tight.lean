-- Prove2me | Theorems.hex_77.hex_4b.Thm_AutobidInapprox_approx_poa_two_minus_inv_cap_tight
-- name    : AutobidInapprox.approx_poa_two_minus_inv_cap_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:36:52.07548+00:00
-- url     : https://prove2.me/theorems/774b50d3-47ae-5e85-8636-41bf1cf03e96
-- title:
--   Approximate equilibria: the bound $\frac{2-\beta}{1-\beta}-\frac1M$ is attained
-- statement:
--   For every multiplier cap $M\ge1$ and every $\beta\in[0,1)$ there is a plain instance with two autobidders, two items and multiplier cap $M$, with values
--
--   $$
--   v=\begin{pmatrix} 1-\beta & (1-\beta)(M-1)\\ M & 0\end{pmatrix}\qquad(\text{rows: autobidders, columns: items}).
--   $$
--
--   This instance has a $\beta$-approximate autobidding equilibrium $(m,x)$ in the sense of Definition 2.5, together with an allocation $y$, such that
--
--   $$
--   \mathrm{Wel}(x)=(1-\beta)M,\qquad \mathrm{Wel}(y)=(2-\beta)M-(1-\beta).
--   $$
--
--   Consequently
--
--   $$
--   (1-\beta)M\cdot\mathrm{Wel}(y)=\bigl((2-\beta)M-(1-\beta)\bigr)\cdot\mathrm{Wel}(x),
--   $$
--
--   so the cap-dependent bound for approximate equilibria is attained. The approximate price of anarchy under cap $M$ is exactly
--
--   $$
--   \frac{2-\beta}{1-\beta}-\frac1M .
--   $$
--
--   For $\beta=0$ this recovers the tight value $2-1/M$ for exact equilibria.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 9) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The approximate price-of-anarchy bound `(2 − β)/(1 − β) − 1/M` is attained** (Definition 2.5
and the argument of Proposition 2.6, arXiv:2602.09110v1, pp. 8-9). For every cap `M ≥ 1` and every
`β ∈ [0, 1)` there is a plain instance with two autobidders and two items and multiplier cap `M`,
having a `β`-approximate autobidding equilibrium `x` of welfare `(1 − β) M` and an allocation `y`
of welfare `(2 − β) M − (1 − β)`; thus `(1 − β) M · Wel(y) = ((2 − β) M − (1 − β)) · Wel(x)`. -/
theorem approx_poa_two_minus_inv_cap_tight (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ IsAllocation y ∧
      I.welfare x = (1 - β) * M ∧ I.welfare y = (2 - β) * M - (1 - β) := by
  sorry

end AutobidInapprox
