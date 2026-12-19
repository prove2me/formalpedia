-- Prove2me | Theorems.hex_62.hex_f7.Thm_CVQKD_Components_bobDensity_aestronglyMeasurable_joint
-- name    : CVQKD.Components.bobDensity_aestronglyMeasurable_joint
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:52.129783+00:00
-- url     : https://prove2.me/theorems/62f70906-9f0d-534d-8f39-fb667e181892
-- title:
--   bob Density aestrongly Measurable joint (Components.MarginalFields)
-- statement:
--   In the `CVQKD.Components.MarginalFields` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.bobDensity_aestronglyMeasurable_joint`) establishes the formalized property **bob Density aestrongly Measurable joint** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Actual unrestricted Bob/Eve marginals, in the genuine trace norm. Single-component facts hold at every valid parameter and every record. Joint facts use the original normalized parameter measure for n at least 4.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 7, importing 13 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.bobDensity_aestronglyMeasurable_joint` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.bobDensity_aestronglyMeasurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobDensity n p.1 p.2) ((normalizedMeasure n η).prod volume)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/MarginalFields.lean#L87-L108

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
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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

theorem CVQKD.Components.bobDensity_aestronglyMeasurable_joint (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobDensity n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by sorry
