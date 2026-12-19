-- Prove2me | Theorems.hex_9d.hex_fb.Thm_CVQKD_Discrete_radialContraction_spec
-- name    : CVQKD.Discrete.radialContraction_spec
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:45:16.904916+00:00
-- url     : https://prove2.me/theorems/9dfbcaea-c2d6-5a66-8803-90cb6f1016be
-- title:
--   radial Contraction spec (Discrete.Synthesis.Contraction)
-- statement:
--   In the `CVQKD.Discrete.Synthesis.Contraction` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.radialContraction_spec`) establishes the formalized property **radial Contraction spec** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 2 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.radialContraction_spec` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.radialContraction_spec (S : H →L[ℂ] H) (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H) (g : Fin K × Fin q → ℂ) : ‖radialContraction S g‖ ≤ 1 ∧ (radialSize g : ℂ) • radialContraction S g = radialMatrix S g`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Synthesis/Contraction.lean#L24-L37

import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_c6.hex_ce.Def_CVQKD_Discrete_Synthesis_Contraction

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
variable {K q : ℕ}

theorem CVQKD.Discrete.radialContraction_spec (S : H →L[ℂ] H)
    (hs : adjoint S ∘L S = ContinuousLinearMap.id ℂ H) (g : Fin K × Fin q → ℂ) :
    ‖radialContraction S g‖ ≤ 1 ∧
    (radialSize g : ℂ) • radialContraction S g = radialMatrix S g := by sorry
