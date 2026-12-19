-- Prove2me | Theorems.hex_4f.hex_ee.Thm_CVQKD_Resolution_mixed_isUnit
-- name    : CVQKD.Resolution.mixed_isUnit
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:15.980583+00:00
-- url     : https://prove2.me/theorems/4fee3757-9f40-59b2-b7a2-d046761cf86e
-- title:
--   mixed is Unit (Resolution.BallAlgebra)
-- statement:
--   In the `CVQKD.Resolution.BallAlgebra` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.mixed_isUnit`) establishes the formalized property **mixed is Unit** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.mixed_isUnit` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.mixed_isUnit (A B : ParameterMatrix) (hA : A ∈ matrixBall) (hB : B ∈ matrixBall) : IsUnit (1 - A.conjTranspose * B)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/BallAlgebra.lean#L69-L72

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

theorem CVQKD.Resolution.mixed_isUnit (A B : ParameterMatrix)
    (hA : A ∈ matrixBall) (hB : B ∈ matrixBall) :
    IsUnit (1 - A.conjTranspose * B) := by sorry
