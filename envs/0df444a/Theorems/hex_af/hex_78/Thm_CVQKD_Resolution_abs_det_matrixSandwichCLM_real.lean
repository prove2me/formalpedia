-- Prove2me | Theorems.hex_af.hex_78.Thm_CVQKD_Resolution_abs_det_matrixSandwichCLM_real
-- name    : CVQKD.Resolution.abs_det_matrixSandwichCLM_real
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:19.670271+00:00
-- url     : https://prove2.me/theorems/af783858-fc50-53f3-89f8-caff45f728ea
-- title:
--   abs det matrix Sandwich CLM real (Resolution.MatrixJacobian)
-- statement:
--   In the `CVQKD.Resolution.MatrixJacobian` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.abs_det_matrixSandwichCLM_real`) establishes the formalized property **abs det matrix Sandwich CLM real** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.abs_det_matrixSandwichCLM_real` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.abs_det_matrixSandwichCLM_real (L R : ParameterMatrix) : |((matrixSandwichCLM L R).restrictScalars ℝ).det| = ‖L.det‖^4 * ‖R.det‖^4`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/MatrixJacobian.lean#L86-L88

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped Kronecker CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.abs_det_matrixSandwichCLM_real (L R : ParameterMatrix) :
    |((matrixSandwichCLM L R).restrictScalars ℝ).det| = ‖L.det‖^4 * ‖R.det‖^4 := by sorry
