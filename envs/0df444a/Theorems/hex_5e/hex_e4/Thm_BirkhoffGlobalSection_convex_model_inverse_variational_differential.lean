-- Prove2me | Theorems.hex_5e.hex_e4.Thm_BirkhoffGlobalSection_convex_model_inverse_variational_differential
-- name    : BirkhoffGlobalSection.convex_model_inverse_variational_differential
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-10-03T21:17:23.068123+00:00
-- url     : https://prove2.me/theorems/5ee41465-19ce-4812-ad99-12a2d9ee94eb
-- title:
--   Convex model inverse variational differential
-- statement:
--   The inverse radial chart satisfies the displayed differentiated field relation on energy-tangent boundary vectors.
--
--   All displayed regularity, tangency, normalization and supplied-data hypotheses of the exact formal statement are retained. This is a conditional result for the defined convex regularization model, not a global-section or index-existence theorem.
-- source:
--   Independent extraction of component 9 of the Proved theorem BirkhoffGlobalSection.reverse_radial_variation_bundle. Original verified source: Solutions/Sol_BirkhoffGlobalSection_reverse_radial_variation_bundle.lean. Exact original component retained.

import Theorems.hex_1a.hex_8d.Thm_BirkhoffGlobalSection_reverse_radial_variation_bundle
open BirkhoffGlobalSection Set Filter SignType
open scoped ContDiff Topology
set_option linter.unusedVariables false


set_option autoImplicit false
set_option maxHeartbeats 800000

theorem BirkhoffGlobalSection.convex_model_inverse_variational_differential :
∀ {μ c : ℝ}
    (M : ConvexRegularizationModel μ c) (y w : Phase) (hy : y ∈ frontier M.body)
    (hw : fderiv ℝ M.modelHamiltonian y w = 0),
    let X : Phase → Phase := fun z =>
      (phaseRadialContact z (hamiltonianVectorField M.modelHamiltonian z))⁻¹ •
        hamiltonianVectorField M.modelHamiltonian z
    fderiv ℝ (fderiv ℝ radialNormalize) y (X y) w +
      fderiv ℝ radialNormalize y (fderiv ℝ X y w) =
      fderiv ℝ (convexModelSphereReebField M) (radialNormalize y)
        (fderiv ℝ radialNormalize y w) := by sorry
