-- Prove2me | Theorems.hex_86.hex_0e.Thm_CVQKD_Discrete_bounded_protected
-- name    : CVQKD.Discrete.bounded_protected
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:58.166475+00:00
-- url     : https://prove2.me/theorems/860e95a6-77f8-568a-8a33-416fc306d775
-- title:
--   bounded protected (Discrete.Assembly.Family)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Family` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.bounded_protected`) establishes the formalized property **bounded protected** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 14, importing 8 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.bounded_protected` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.bounded_protected {R : ℝ} (hR : 0 < R) : boundedRows (normalizedMeasure n η) L (filteredWave n R)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Family.lean#L77-L80

import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_82.hex_91.Def_CVQKD_Discrete_Assembly_Measurable
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_89.hex_36.Def_CVQKD_Discrete_Assembly_WaveCost
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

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
open MeasureTheory.Measure
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)
variable (hn : 4 ≤ n) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
include hn h0 h1

theorem CVQKD.Discrete.bounded_protected {R : ℝ} (hR : 0 < R) :
    boundedRows (normalizedMeasure n η) L (filteredWave n R) := by sorry
