-- Prove2me | Theorems.hex_5e.hex_8e.Thm_CVQKD_Resolution_ballMap_denominator
-- name    : CVQKD.Resolution.ballMap_denominator
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:07.344364+00:00
-- url     : https://prove2.me/theorems/5e8eae53-e862-5dc9-8b90-bfd083d3ab2c
-- title:
--   ball Map denominator (Resolution.Automorphism)
-- statement:
--   In the `CVQKD.Resolution.Automorphism` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.ballMap_denominator`) establishes the formalized property **ball Map denominator** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 4 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.ballMap_denominator` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.ballMap_denominator (A Z : ParameterMatrix) (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) : 1 - A.conjTranspose * ballMap A Z = rightRoot A * (1 - A.conjTranspose * Z)⁻¹ * rightRoot A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Automorphism.lean#L86-L108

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

theorem CVQKD.Resolution.ballMap_denominator (A Z : ParameterMatrix)
    (hA : A ∈ matrixBall) (hZ : Z ∈ matrixBall) :
    1 - A.conjTranspose * ballMap A Z =
      rightRoot A * (1 - A.conjTranspose * Z)⁻¹ * rightRoot A := by sorry
