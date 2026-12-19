-- Prove2me | Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
-- name    : CVQKD.Operator.measurableSet_truncatedDomain
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:24.713828+00:00
-- url     : https://prove2.me/theorems/b2db2ac6-4ad6-51b7-a6c9-1d8f7e1bcca9
-- title:
--   measurable Set truncated Domain (Operator.Domain)
-- statement:
--   In the `CVQKD.Operator.Domain` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.measurableSet_truncatedDomain`) establishes the formalized property **measurable Set truncated Domain** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.measurableSet_truncatedDomain` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.measurableSet_truncatedDomain (η : ℝ) : MeasurableSet (truncatedDomain η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Domain.lean#L16-L17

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

theorem CVQKD.Operator.measurableSet_truncatedDomain (η : ℝ) : MeasurableSet (truncatedDomain η) := by sorry
