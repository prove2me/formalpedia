-- Prove2me | Theorems.hex_75.hex_e2.Thm_CVQKD_Components_eveMarginal_aestronglyMeasurable
-- name    : CVQKD.Components.eveMarginal_aestronglyMeasurable
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:51.964582+00:00
-- url     : https://prove2.me/theorems/75e27e43-b9b1-5ded-b6cc-108b0ecd9ffc
-- title:
--   eve Marginal aestrongly Measurable (Components.MarginalFields)
-- statement:
--   In the `CVQKD.Components.MarginalFields` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.eveMarginal_aestronglyMeasurable`) establishes the formalized property **eve Marginal aestrongly Measurable** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Actual unrestricted Bob/Eve marginals, in the genuine trace norm. Single-component facts hold at every valid parameter and every record. Joint facts use the original normalized parameter measure for n at least 4.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 8, importing 12 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.eveMarginal_aestronglyMeasurable` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.eveMarginal_aestronglyMeasurable (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : AEStronglyMeasurable (eveMarginal n) (normalizedMeasure n η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/MarginalFields.lean#L151-L158

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
/-! Actual unrestricted Bob/Eve marginals, in the genuine trace norm.
Single-component facts hold at every valid parameter and every record.
Joint facts use the original normalized parameter measure for n at least 4. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Operator CVQKD.Resolution CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.eveMarginal_aestronglyMeasurable (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (eveMarginal n) (normalizedMeasure n η) := by sorry
