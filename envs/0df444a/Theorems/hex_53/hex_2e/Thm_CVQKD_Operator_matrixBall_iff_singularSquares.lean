-- Prove2me | Theorems.hex_53.hex_2e.Thm_CVQKD_Operator_matrixBall_iff_singularSquares
-- name    : CVQKD.Operator.matrixBall_iff_singularSquares
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:55.999283+00:00
-- url     : https://prove2.me/theorems/532e86e9-ba08-5124-bd1f-ae12a55eef5a
-- title:
--   matrix Ball iff singular Squares (Operator.RadialSpectrum)
-- statement:
--   In the `CVQKD.Operator.RadialSpectrum` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.matrixBall_iff_singularSquares`) establishes the formalized property **matrix Ball iff singular Squares** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.matrixBall_iff_singularSquares` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.matrixBall_iff_singularSquares (A : ParameterMatrix) : A ∈ matrixBall ↔ singularSquareX A < 1 ∧ singularSquareY A < 1`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialSpectrum.lean#L115-L127

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.matrixBall_iff_singularSquares (A : ParameterMatrix) :
    A ∈ matrixBall ↔ singularSquareX A < 1 ∧ singularSquareY A < 1 := by sorry
