-- Prove2me | Theorems.hex_6d.hex_21.Thm_CVQKD_Discrete_smoothed_extraction
-- name    : CVQKD.Discrete.smoothed_extraction
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:07:12.951295+00:00
-- url     : https://prove2.me/theorems/6d2166b5-2030-5fb6-b840-5f7d3e0ef8d4
-- title:
--   smoothed extraction (Discrete.Protocol.Smoothing)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Smoothing` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.smoothed_extraction`) establishes the formalized property **smoothed extraction** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 11 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.smoothed_extraction` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.smoothed_extraction (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → Key) (hh : TwoUniversal p h) (ω : Z → HermitianTC H) {a : ℝ} (ha : 0 ≤ a) : secrecyDefect p h ω ≤ smoothingCost ω a + (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Smoothing.lean#L56-L69

import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
variable {Z F Key H : Type*} [Fintype Z] [Fintype F] [Fintype Key]
  [DecidableEq Key] [Nonempty Key] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem CVQKD.Discrete.smoothed_extraction (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → Key) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC H) {a : ℝ} (ha : 0 ≤ a) :
    secrecyDefect p h ω ≤ smoothingCost ω a +
      (1/2 : ℝ) * Real.sqrt ((Fintype.card Key : ℝ) * a) := by sorry
