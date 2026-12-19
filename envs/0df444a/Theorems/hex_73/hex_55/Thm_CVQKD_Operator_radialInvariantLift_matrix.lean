-- Prove2me | Theorems.hex_73.hex_55.Thm_CVQKD_Operator_radialInvariantLift_matrix
-- name    : CVQKD.Operator.radialInvariantLift_matrix
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:59.459836+00:00
-- url     : https://prove2.me/theorems/7355d150-60e0-56e8-80cb-574629e79391
-- title:
--   radial Invariant Lift matrix (Operator.RadialSpectrum)
-- statement:
--   In the `CVQKD.Operator.RadialSpectrum` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Operator.radialInvariantLift_matrix`) establishes the formalized property **radial Invariant Lift matrix** within the truncated coherent-mixture operators, domains, and finite-dimensional pair-sector compressions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.radialInvariantLift_matrix` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Operator.radialInvariantLift_matrix {E : Type*} (F : ℝ → ℝ → E) (hF : ∀ x y, F x y = F y x) (A : ParameterMatrix) : radialInvariantLift F (A.conjTranspose*A).trace.re (Complex.normSq A.det) = F (singularSquareX A) (singularSquareY A)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Operator/RadialSpectrum.lean#L45-L50

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_91.hex_a6.Def_CVQKD_Operator_RadialSpectrum

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem CVQKD.Operator.radialInvariantLift_matrix {E : Type*} (F : ℝ → ℝ → E)
    (hF : ∀ x y, F x y = F y x) (A : ParameterMatrix) :
    radialInvariantLift F (A.conjTranspose*A).trace.re (Complex.normSq A.det) =
      F (singularSquareX A) (singularSquareY A) := by sorry
