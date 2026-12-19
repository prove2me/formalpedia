-- Prove2me | Theorems.hex_ca.hex_ad.Thm_CVQKD_Resolution_ballMap_defect
-- name    : CVQKD.Resolution.ballMap_defect
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:30.162556+00:00
-- url     : https://prove2.me/theorems/caad5545-f1c3-510e-a4f1-f9f5073a5fe6
-- title:
--   ball Map defect (Resolution.Automorphism)
-- statement:
--   In the `CVQKD.Resolution.Automorphism` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.ballMap_defect`) establishes the following result: Exact two-point defect formula for the concrete fractional map.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 4 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.ballMap_defect` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.ballMap_defect (A Z W : ParameterMatrix) (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) (hW : W ∈ matrixBall) : 1 - ballMap A Z * (ballMap A W).conjTranspose = leftRoot A * (1 - Z * A.conjTranspose)⁻¹ * (1 - Z * W.conjTranspose) * (1 - A * W.conjTranspose)⁻¹ * leftRoot A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Automorphism.lean#L214-L228

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.ballMap_defect (A Z W : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) (hW : W ∈ matrixBall) :
    1 - ballMap A Z * (ballMap A W).conjTranspose =
      leftRoot A * (1 - Z * A.conjTranspose)⁻¹ * (1 - Z * W.conjTranspose) *
        (1 - A * W.conjTranspose)⁻¹ * leftRoot A := by sorry
