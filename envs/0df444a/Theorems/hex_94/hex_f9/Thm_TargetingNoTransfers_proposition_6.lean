-- Prove2me | Theorems.hex_94.hex_f9.Thm_TargetingNoTransfers_proposition_6
-- name    : TargetingNoTransfers.proposition_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:01:12.039726+00:00
-- url     : https://prove2.me/theorems/94f91e25-6d21-5587-bf02-68cdd20f4562
-- title:
--   Proposition 6 — U is IC-implementable iff U is convex and satisfies (R)
-- statement:
--   Let $N\ge2$ and $U:\Gamma\to\mathbb R_+$. There is an allocation rule $x:\Gamma\to\mathbb R^N_+$ satisfying (IC') with $U(\theta)=\theta\cdot x(\theta)$ for every $\theta\in\Gamma$ if and only if $U$ is convex on $\Gamma$ and satisfies (R): for every $i$ and $\theta,\theta'\in\Gamma$ with $\theta\succ_i\theta'$, $U(\theta')/\theta'_i\ge U(\theta)/\theta_i$.
--
--   Differences from the source:
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Proposition 6, p. 32

import Mathlib
import Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace

open MeasureTheory

namespace TargetingNoTransfers

/-- **Proposition 6** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Proposition 6, p. 32). A function `U : Γ → ℝ_+` is the indirect
utility function of some allocation rule `x : Γ → ℝ^N_+` satisfying (IC') if and only if `U` is
convex and satisfies (R): for every `i` and `θ, θ' ∈ Γ` with `θ ≻_i θ'`,
`U(θ')/θ'_i ≥ U(θ)/θ_i`.

**Formalization Note.** `U` is nonnegative on `Γ`; "indirect utility of `x`" is
`U(θ) = θ · x(θ)` for every `θ ∈ Γ`; no measurability is imposed on `x` (none is in the
statement). The result involves no primitives, only `N ≥ 2`.
-/
theorem proposition_6 {N : ℕ} (hN : 2 ≤ N) (U : Pt N → ℝ) (hU : ∀ θ ∈ simplex N, 0 ≤ U θ) :
    (∃ x : Pt N → Pt N, IsAllocation x ∧ IsIC x ∧ ∀ θ ∈ simplex N, U θ = dot θ (x θ)) ↔
      ConvexOn ℝ (simplex N) U ∧ CondR U := by sorry

end TargetingNoTransfers
