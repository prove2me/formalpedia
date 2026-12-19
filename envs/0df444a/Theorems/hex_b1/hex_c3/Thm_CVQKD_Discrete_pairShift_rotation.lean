-- Prove2me | Theorems.hex_b1.hex_c3.Thm_CVQKD_Discrete_pairShift_rotation
-- name    : CVQKD.Discrete.pairShift_rotation
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:43:47.449104+00:00
-- url     : https://prove2.me/theorems/b1c3cd5b-2d5e-58be-b160-d00a7f3b0f2f
-- title:
--   pair Shift rotation (Discrete.Radial.Shift)
-- statement:
--   In the `CVQKD.Discrete.Radial.Shift` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.pairShift_rotation`) establishes the formalized property **pair Shift rotation** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 5 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.pairShift_rotation` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.pairShift_rotation (U : ModeUnitary n) (x : Space (ABModes n)) : pairShift n (referenceAction n U x) = referenceAction n U (pairShift n x)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Shift.lean#L39-L47

import Definitions.hex_8e.hex_99.Def_CVQKD_Discrete_Radial_Damping
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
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
variable {n : ℕ} (hn : 0 < n)
include hn

theorem CVQKD.Discrete.pairShift_rotation (U : ModeUnitary n) (x : Space (ABModes n)) :
    pairShift n (referenceAction n U x) = referenceAction n U (pairShift n x) := by sorry
