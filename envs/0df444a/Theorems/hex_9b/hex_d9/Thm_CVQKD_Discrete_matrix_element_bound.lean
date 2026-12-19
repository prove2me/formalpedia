-- Prove2me | Theorems.hex_9b.hex_d9.Thm_CVQKD_Discrete_matrix_element_bound
-- name    : CVQKD.Discrete.matrix_element_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:44:10.253253+00:00
-- url     : https://prove2.me/theorems/9bd93ca4-8d2d-5497-be61-5375969368c9
-- title:
--   matrix element bound (Discrete.Radial.Norms)
-- statement:
--   In the `CVQKD.Discrete.Radial.Norms` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.matrix_element_bound`) establishes the formalized property **matrix element bound** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.matrix_element_bound` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.matrix_element_bound (K q : ℕ) (x y : H) : (∑ i : Fin K × Fin q, ‖inner ℂ y (matrixUnit S i.1 i.2 x)‖^2) ≤ ‖y‖^2 * ‖x‖^2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Norms.lean#L46-L59

import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H)
include hs

theorem CVQKD.Discrete.matrix_element_bound (K q : ℕ) (x y : H) :
    (∑ i : Fin K × Fin q, ‖inner ℂ y (matrixUnit S i.1 i.2 x)‖^2) ≤ ‖y‖^2 * ‖x‖^2 := by sorry
