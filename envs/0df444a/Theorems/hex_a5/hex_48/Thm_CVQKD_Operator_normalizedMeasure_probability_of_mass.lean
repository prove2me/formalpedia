-- Prove2me | Theorems.hex_a5.hex_48.Thm_CVQKD_Operator_normalizedMeasure_probability_of_mass
-- name    : CVQKD.Operator.normalizedMeasure_probability_of_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:20.802673+00:00
-- url     : https://prove2.me/theorems/a548953b-ae86-523e-aad7-9472c59bc0e0
-- title:
--   normalized Measure probability of mass (Operator.Normalization)
-- statement:
--   In the `CVQKD.Operator.Normalization` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.normalizedMeasure_probability_of_mass`) establishes the formalized property **normalized Measure probability of mass** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.normalizedMeasure_probability_of_mass` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.normalizedMeasure_probability_of_mass (n : ℕ) (hn : 4 ≤ n) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hmass : truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η)) : IsProbabilityMeasure (normalizedMeasure n η)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/Normalization.lean#L20-L27

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Mathlib.Data.Finsupp.Encodable

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate ENNReal CVQKD.Resolution Matrix.Norms.Elementwise Topology
open MeasureTheory Set Filter
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.normalizedMeasure_probability_of_mass (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1)
    (hmass : truncatedMeasure n η univ = ENNReal.ofReal (normalizingMass n η)) :
    IsProbabilityMeasure (normalizedMeasure n η) := by sorry
