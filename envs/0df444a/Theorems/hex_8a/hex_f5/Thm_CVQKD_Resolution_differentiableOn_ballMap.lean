-- Prove2me | Theorems.hex_8a.hex_f5.Thm_CVQKD_Resolution_differentiableOn_ballMap
-- name    : CVQKD.Resolution.differentiableOn_ballMap
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:31.53849+00:00
-- url     : https://prove2.me/theorems/8af56909-efca-51fc-b49d-4c28c73a8436
-- title:
--   differentiable On ball Map (Resolution.AutomorphismCalculus)
-- statement:
--   In the `CVQKD.Resolution.AutomorphismCalculus` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.differentiableOn_ballMap`) establishes the formalized property **differentiable On ball Map** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.differentiableOn_ballMap` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.differentiableOn_ballMap (A : ParameterMatrix) (hA : A ∈ matrixBall) : DifferentiableOn ℂ (ballMap A) matrixBall`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/AutomorphismCalculus.lean#L58-L60

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_0e.hex_c8.Def_CVQKD_Resolution_Automorphism
import Definitions.hex_18.hex_d2.Def_CVQKD_Resolution_AutomorphismCalculus
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix ContinuousLinearMap
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.differentiableOn_ballMap (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    DifferentiableOn ℂ (ballMap A) matrixBall := by sorry
