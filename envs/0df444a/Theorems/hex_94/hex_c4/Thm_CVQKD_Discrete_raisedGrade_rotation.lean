-- Prove2me | Theorems.hex_94.hex_c4.Thm_CVQKD_Discrete_raisedGrade_rotation
-- name    : CVQKD.Discrete.raisedGrade_rotation
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:42:43.122433+00:00
-- url     : https://prove2.me/theorems/94c42ac7-2596-5e94-98c5-f5d223c84232
-- title:
--   raised Grade rotation (Discrete.Radial.Grading)
-- statement:
--   In the `CVQKD.Discrete.Radial.Grading` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.raisedGrade_rotation`) establishes the formalized property **raised Grade rotation** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.raisedGrade_rotation` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.raisedGrade_rotation (n q : ℕ) (U : ModeUnitary n) (x : Space (ABModes n)) : raisedGrade n q (secondQuantization (copyRotation n U) x) = secondQuantization (copyRotation n U) (raisedGrade n q x)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Grading.lean#L36-L40

import Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
import Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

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
variable {M : Type*}

theorem CVQKD.Discrete.raisedGrade_rotation (n q : ℕ) (U : ModeUnitary n) (x : Space (ABModes n)) :
    raisedGrade n q (secondQuantization (copyRotation n U) x) =
    secondQuantization (copyRotation n U) (raisedGrade n q x) := by sorry
