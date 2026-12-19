-- Prove2me | Theorems.hex_4b.hex_33.Thm_CVQKD_Discrete_radialMatrix_bound
-- name    : CVQKD.Discrete.radialMatrix_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:06.057043+00:00
-- url     : https://prove2.me/theorems/4b3333c3-9101-5a53-bdb7-0a431a8713dd
-- title:
--   radial Matrix bound (Discrete.Radial.Matrix)
-- statement:
--   In the `CVQKD.Discrete.Radial.Matrix` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.radialMatrix_bound`) establishes the formalized property **radial Matrix bound** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 2 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.radialMatrix_bound` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.radialMatrix_bound : ‖radialMatrix S g‖ ≤ radialSize g`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Matrix.lean#L46-L61

import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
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
  {K q : ℕ} (g : Fin K × Fin q → ℂ)
include hs

theorem CVQKD.Discrete.radialMatrix_bound : ‖radialMatrix S g‖ ≤ radialSize g := by sorry
