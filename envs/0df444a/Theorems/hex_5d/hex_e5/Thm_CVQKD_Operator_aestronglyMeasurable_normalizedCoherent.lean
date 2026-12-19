-- Prove2me | Theorems.hex_5d.hex_e5.Thm_CVQKD_Operator_aestronglyMeasurable_normalizedCoherent
-- name    : CVQKD.Operator.aestronglyMeasurable_normalizedCoherent
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:12.780289+00:00
-- url     : https://prove2.me/theorems/5de5015c-a216-5a3d-a434-82df175ea921
-- title:
--   aestrongly Measurable normalized Coherent (Operator.Mixture)
-- statement:
--   In the `CVQKD.Operator.Mixture` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.aestronglyMeasurable_normalizedCoherent`) establishes the following result: Strong measurability is obtained from the actual convergent finite-sector sums.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 8 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.aestronglyMeasurable_normalizedCoherent` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.aestronglyMeasurable_normalizedCoherent (n : ℕ) (hn : 0 < n) {η : ℝ} (hη : η < 1) : AEStronglyMeasurable (normalizedCoherent n) (truncatedMeasure n η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Mixture.lean#L12-L25

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Mathlib.Data.Finsupp.Encodable

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.aestronglyMeasurable_normalizedCoherent (n : ℕ) (hn : 0 < n)
    {η : ℝ} (hη : η < 1) :
    AEStronglyMeasurable (normalizedCoherent n) (truncatedMeasure n η) := by sorry
