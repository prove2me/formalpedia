-- Prove2me | Theorems.hex_49.hex_b2.Thm_CVQKD_Operator_isFiniteMeasure_truncatedMeasure
-- name    : CVQKD.Operator.isFiniteMeasure_truncatedMeasure
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:14.052638+00:00
-- url     : https://prove2.me/theorems/49b2c699-641b-574b-93b5-88ff5a6fd847
-- title:
--   is Finite Measure truncated Measure (Operator.Domain)
-- statement:
--   In the `CVQKD.Operator.Domain` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.isFiniteMeasure_truncatedMeasure`) establishes the formalized property **is Finite Measure truncated Measure** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 4 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.isFiniteMeasure_truncatedMeasure` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.isFiniteMeasure_truncatedMeasure (n : ℕ) {η : ℝ} (hη : η < 1) : IsFiniteMeasure (truncatedMeasure n η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Domain.lean#L42-L56

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.isFiniteMeasure_truncatedMeasure (n : ℕ) {η : ℝ} (hη : η < 1) :
    IsFiniteMeasure (truncatedMeasure n η) := by sorry
