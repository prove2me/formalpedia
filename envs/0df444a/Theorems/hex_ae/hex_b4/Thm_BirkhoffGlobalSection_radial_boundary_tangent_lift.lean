-- Prove2me | Theorems.hex_ae.hex_b4.Thm_BirkhoffGlobalSection_radial_boundary_tangent_lift
-- name    : BirkhoffGlobalSection.radial_boundary_tangent_lift
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-10-03T21:11:50.732986+00:00
-- url     : https://prove2.me/theorems/aeb4a2da-fe7b-4532-a953-797b3c619fe5
-- title:
--   Radial boundary tangent lift
-- statement:
--   For a positive differentiable radial chart whose image locally lies in a regular level set, an energy-tangent vector has the stated explicit sphere-tangent lift. The chart derivative maps that lift to the original vector.
--
--   All displayed regularity, tangency, normalization and supplied-data hypotheses of the exact formal statement are retained.
-- source:
--   Independent extraction of component 3 of the Proved theorem BirkhoffGlobalSection.radial_characteristic_bundle. Original verified source: Solutions/Sol_BirkhoffGlobalSection_radial_characteristic_bundle.lean. Exact original component retained.

import Theorems.hex_e0.hex_db.Thm_BirkhoffGlobalSection_radial_characteristic_bundle
open BirkhoffGlobalSection Set Filter SignType
open scoped ContDiff Topology
set_option linter.unusedVariables false


set_option autoImplicit false
set_option maxHeartbeats 800000

theorem BirkhoffGlobalSection.radial_boundary_tangent_lift :
∀ (a F : Phase → ℝ) (u X : Phase)
    (hu : u ∈ unitThreeSphere) (ha : DifferentiableAt ℝ a u) (hpos : 0 < a u)
    (hF : DifferentiableAt ℝ F (a u • u))
    (hzero : (fun x : Phase => F (a x • x)) =ᶠ[nhds u] (fun _ => (0 : ℝ)))
    (hrad : fderiv ℝ F (a u • u) u ≠ 0)
    (hX : fderiv ℝ F (a u • u) X = 0),
    let T := (a u)⁻¹ • X -
      ((a u)⁻¹ * (u 0 * X 0 + u 1 * X 1 + u 2 * X 2 + u 3 * X 3)) • u
    (u 0 * T 0 + u 1 * T 1 + u 2 * T 2 + u 3 * T 3 = 0) ∧
      fderiv ℝ (fun x : Phase => a x • x) u T = X ∧
      (∀ w : Phase, fderiv ℝ F (a u • u)
        (fderiv ℝ (fun x : Phase => a x • x) u w) = 0) := by sorry
