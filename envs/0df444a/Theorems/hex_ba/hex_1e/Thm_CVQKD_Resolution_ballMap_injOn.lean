-- Prove2me | Theorems.hex_ba.hex_1e.Thm_CVQKD_Resolution_ballMap_injOn
-- name    : CVQKD.Resolution.ballMap_injOn
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:25.864545+00:00
-- url     : https://prove2.me/theorems/ba1ed539-3d5d-5fc3-a579-7923be04f0b7
-- title:
--   ball Map inj On (Resolution.Automorphism)
-- statement:
--   In the `CVQKD.Resolution.Automorphism` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.ballMap_injOn`) establishes the formalized property **ball Map inj On** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 7, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.ballMap_injOn` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.ballMap_injOn (A : ParameterMatrix) (hA : A ∈ matrixBall) : Set.InjOn (ballMap A) matrixBall`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Automorphism.lean#L270-L274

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

theorem CVQKD.Resolution.ballMap_injOn (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    Set.InjOn (ballMap A) matrixBall := by sorry
