-- Prove2me | Theorems.hex_88.hex_b0.Thm_CVQKD_Operator_truncatedMeasure_univ
-- name    : CVQKD.Operator.truncatedMeasure_univ
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:21.082571+00:00
-- url     : https://prove2.me/theorems/88b004da-9b67-5cca-adb5-147954d9a8dc
-- title:
--   truncated Measure univ (Operator.RadialPushforward)
-- statement:
--   In the `CVQKD.Operator.RadialPushforward` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.truncatedMeasure_univ`) establishes the formalized property **truncated Measure univ** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 7 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.truncatedMeasure_univ` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.truncatedMeasure_univ {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) : truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialPushforward.lean#L180-L195

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_fa.hex_63.Def_CVQKD_Operator_ColumnRadial
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_87.hex_73.Def_CVQKD_Operator_RadialMass
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.truncatedMeasure_univ {n : ℕ} (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η) := by sorry
