-- Prove2me | Theorems.hex_b2.hex_8a.Thm_FiniteEnergyPlane_eventually_reeb_notMem_range_fderiv_of_charField_eq_zero
-- name    : FiniteEnergyPlane.eventually_reeb_notMem_range_fderiv_of_charField_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T21:31:49.376708+00:00
-- url     : https://prove2.me/theorems/b28a7ae9-4566-567d-91f0-5892b3ee4f52
-- title:
--   Transversality of the Reeb field near a tangency point of an embedded disk
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with Reeb field $R$ of $\lambda_0|_S$, and let $e:\mathbb{C}\to\mathbb{R}^4$ be a smooth map embedding the disk $|z|<\rho$ into $S$. Let $V_e$ be its characteristic field on the parameter plane, $(ds\wedge dt)(V_e,\cdot)=e^*\lambda_0$. If $|z_0|<\rho$ and $V_e(z_0)=0$, then for all $z$ in a neighbourhood of $z_0$
--   $$R(e(z))\notin \operatorname{im} De(z).$$
--
--   So the disk is transverse to the Reeb field near every point where it is tangent to the contact structure. This is used to modify a spanning disk near its singular point.
--
--   **Formalization Note** The embedding hypothesis is `IsEmbeddedDisk H e ρ`, the characteristic field is `charField`, and the conclusion is an `∀ᶠ z in 𝓝 z₀` statement about `Set.range (fderiv ℝ e z)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 4; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Near a point where its characteristic field vanishes, an embedded disk in `S` is transverse to
the Reeb field: if `charField e z₀ = 0` for a point `z₀` of the embedded disk `e`, then for all `z`
close to `z₀` the Reeb vector `R(e z)` does not lie in the image of `De(z)`. -/
theorem eventually_reeb_notMem_range_fderiv_of_charField_eq_zero (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) ρ) (h0 : charField e z₀ = 0) :
    ∀ᶠ z in 𝓝 z₀, reeb H (e z) ∉ Set.range (fderiv ℝ e z) := by
  sorry

end FiniteEnergyPlane
