-- Prove2me | Theorems.hex_9b.hex_ef.Thm_FiniteEnergyPlane_fderivWithin_halfDisk_one_mem_of_real
-- name    : FiniteEnergyPlane.fderivWithin_halfDisk_one_mem_of_real
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T10:55:37.174129+00:00
-- url     : https://prove2.me/theorems/9befd3e1-0894-5445-817c-bf89c7b63fac
-- title:
--   Tangential derivatives on the real axis keep a closed-subspace boundary condition of a half-disk map
-- statement:
--   Let $E$ be a real normed space, $L\subseteq E$ a closed linear subspace, and
--   $$D^+=\{|z|<1,\ \operatorname{Im}z\ge0\}.$$
--   Let $u:\mathbb C\to E$ be differentiable within $D^+$ at every point of $D^+$, and suppose $u(z)\in L$ for every real $z$ with $|z|<1$. Then for every real $z$ with $|z|<1$, the derivative of $u$ within $D^+$ at $z$, applied to the real unit direction $1$, lies in $L$.
--
--   Role: the derivative of a boundary condition along the real axis of a half-disk.
--
--   **Formalization Note** The derivative is `fderivWithin ℝ u {z | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1`; differentiability is `DifferentiableOn ℝ u {z | ‖z‖ < 1 ∧ 0 ≤ z.im}`.
-- source:
--   Standard real analysis

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

/-- Let `u` be a map from the half-disk `D⁺ = {|z| < 1, Im z ≥ 0}` to a real normed space `E`,
differentiable within `D⁺` at every point, and taking values in a closed subspace `L ⊆ E` at every
real point of `D⁺`. Then at every real point `z` of `D⁺` the derivative of `u` within `D⁺` in the
real direction lies in `L`. -/
theorem fderivWithin_halfDisk_one_mem_of_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℝ E) (hLc : IsClosed (L : Set E)) (u : ℂ → E)
    (hu : DifferentiableOn ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im})
    (hbdry : ∀ z : ℂ, ‖z‖ < 1 → z.im = 0 → u z ∈ L) (z : ℂ) (hz : ‖z‖ < 1) (hz0 : z.im = 0) :
    fderivWithin ℝ u {z : ℂ | ‖z‖ < 1 ∧ 0 ≤ z.im} z 1 ∈ L := by
  sorry

end FiniteEnergyPlane
