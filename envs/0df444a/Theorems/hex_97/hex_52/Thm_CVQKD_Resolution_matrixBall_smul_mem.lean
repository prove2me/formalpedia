-- Prove2me | Theorems.hex_97.hex_52.Thm_CVQKD_Resolution_matrixBall_smul_mem
-- name    : CVQKD.Resolution.matrixBall_smul_mem
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:40.387669+00:00
-- url     : https://prove2.me/theorems/975277c1-215f-5bfc-a938-7b5f1f71f7df
-- title:
--   matrix Ball smul mem (Resolution.CircularMean)
-- statement:
--   In the `CVQKD.Resolution.CircularMean` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.matrixBall_smul_mem`) establishes the formalized property **matrix Ball smul mem** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.matrixBall_smul_mem` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.matrixBall_smul_mem (A : ParameterMatrix) (hA : A ∈ matrixBall) (z : ℂ) (hz : ‖z‖ ≤ 1) : z • A ∈ matrixBall`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/CircularMean.lean#L52-L64

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.matrixBall_smul_mem (A : ParameterMatrix) (hA : A ∈ matrixBall)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : z • A ∈ matrixBall := by sorry
