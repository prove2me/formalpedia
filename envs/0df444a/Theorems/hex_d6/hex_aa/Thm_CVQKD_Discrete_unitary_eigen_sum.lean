-- Prove2me | Theorems.hex_d6.hex_aa.Thm_CVQKD_Discrete_unitary_eigen_sum
-- name    : CVQKD.Discrete.unitary_eigen_sum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:32:43.921364+00:00
-- url     : https://prove2.me/theorems/d6aa6b77-6987-561c-9ed3-c84d2549fe8e
-- title:
--   unitary eigen sum (Discrete.Covariance.Geometric)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Geometric` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.unitary_eigen_sum`) establishes the formalized property **unitary eigen sum** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.unitary_eigen_sum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.unitary_eigen_sum (b : HilbertBasis I ℂ H) (U : H ≃ₗᵢ[ℂ] H) (A : H →L[ℂ] H) (f : I → ℝ) (he : ∀ i, A (U (b i)) = (f i:ℂ) • U (b i)) (u : H) : HasSum (fun k : I => f k * ‖inner ℂ (U (b k)) u‖^2) (inner ℂ u (A u)).re`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Geometric.lean#L47-L61

import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_18.hex_18.Def_CVQKD_Discrete_Covariance_Tilt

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
omit [CompleteSpace H]

theorem CVQKD.Discrete.unitary_eigen_sum (b : HilbertBasis I ℂ H) (U : H ≃ₗᵢ[ℂ] H)
    (A : H →L[ℂ] H) (f : I → ℝ)
    (he : ∀ i, A (U (b i)) = (f i:ℂ) • U (b i)) (u : H) :
    HasSum (fun k : I => f k * ‖inner ℂ (U (b k)) u‖^2) (inner ℂ u (A u)).re := by sorry
