-- Prove2me | Theorems.hex_72.hex_be.Thm_CVQKD_Operator_truncatedOperator_isPositive
-- name    : CVQKD.Operator.truncatedOperator_isPositive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:25.019682+00:00
-- url     : https://prove2.me/theorems/72beffa4-3b71-512c-83df-5c80e2b91dbb
-- title:
--   truncated Operator is Positive (Operator.Mixture)
-- statement:
--   In the `CVQKD.Operator.Mixture` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.truncatedOperator_isPositive`) establishes the formalized property **truncated Operator is Positive** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.truncatedOperator_isPositive` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.truncatedOperator_isPositive (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) : (truncatedOperator n η).IsPositive`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Mixture.lean#L57-L59

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Data.Finsupp.Encodable

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.truncatedOperator_isPositive (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) :
    (truncatedOperator n η).IsPositive := by sorry
