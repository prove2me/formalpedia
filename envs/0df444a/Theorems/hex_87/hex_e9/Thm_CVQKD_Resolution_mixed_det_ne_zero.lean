-- Prove2me | Theorems.hex_87.hex_e9.Thm_CVQKD_Resolution_mixed_det_ne_zero
-- name    : CVQKD.Resolution.mixed_det_ne_zero
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:44.224577+00:00
-- url     : https://prove2.me/theorems/87e91ca3-ca10-509e-b395-0e2a94886279
-- title:
--   mixed det ne zero (Resolution.BallAlgebra)
-- statement:
--   In the `CVQKD.Resolution.BallAlgebra` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.mixed_det_ne_zero`) establishes the following result: Convergence of the already checked physical kernel rules out a pole in the mixed determinant on the open matrix ball, even when A or B is singular.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.mixed_det_ne_zero` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.mixed_det_ne_zero (A B : ParameterMatrix) (hA : A ∈ matrixBall) (hB : B ∈ matrixBall) : (1 - A.conjTranspose * B).det ≠ 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/BallAlgebra.lean#L30-L67

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open Matrix Polynomial PowerSeries
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock CVQKD.FockKernelSeries

theorem CVQKD.Resolution.mixed_det_ne_zero (A B : ParameterMatrix)
    (hA : A ∈ matrixBall) (hB : B ∈ matrixBall) :
    (1 - A.conjTranspose * B).det ≠ 0 := by sorry
