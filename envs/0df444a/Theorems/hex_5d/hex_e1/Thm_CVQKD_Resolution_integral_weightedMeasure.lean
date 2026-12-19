-- Prove2me | Theorems.hex_5d.hex_e1.Thm_CVQKD_Resolution_integral_weightedMeasure
-- name    : CVQKD.Resolution.integral_weightedMeasure
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:01.754498+00:00
-- url     : https://prove2.me/theorems/5de130d8-7d80-5965-84bb-d6787921c57f
-- title:
--   integral weighted Measure (Resolution.WeightedMeasure)
-- statement:
--   In the `CVQKD.Resolution.WeightedMeasure` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.integral_weightedMeasure`) establishes the formalized property **integral weighted Measure** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.integral_weightedMeasure` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.integral_weightedMeasure {n : ℕ} (hn : 4 ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ParameterMatrix → E) : (∫ A, f A ∂weightedMeasure n) = ∫ A in matrixBall, weightedDensity n A • f A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/WeightedMeasure.lean#L38-L47

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_f9.Def_CVQKD_Resolution_Integrability
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.integral_weightedMeasure {n : ℕ} (hn : 4 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ParameterMatrix → E) :
    (∫ A, f A ∂weightedMeasure n) = ∫ A in matrixBall, weightedDensity n A • f A := by sorry
