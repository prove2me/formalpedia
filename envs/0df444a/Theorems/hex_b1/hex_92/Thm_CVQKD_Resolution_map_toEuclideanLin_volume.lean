-- Prove2me | Theorems.hex_b1.hex_92.Thm_CVQKD_Resolution_map_toEuclideanLin_volume
-- name    : CVQKD.Resolution.map_toEuclideanLin_volume
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:51.527081+00:00
-- url     : https://prove2.me/theorems/b1927c2d-8994-5f1b-9d99-441099b0bbff
-- title:
--   map to Euclidean Lin volume (Resolution.MatrixBallMass)
-- statement:
--   In the `CVQKD.Resolution.MatrixBallMass` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.map_toEuclideanLin_volume`) establishes the formalized property **map to Euclidean Lin volume** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   Module context: Exact determinant-weight mass on the literal complex 2×2 matrix ball. The column substitution `(z,v) ↦ [z, sqrt(I-zz†)v]` has real fiber Jacobian `1-‖z‖²` and determinant defect `(1-‖z‖²)(1-‖v‖²)`. Both claims and the domain bijection are proved below. Ordinary coordinate-volume preservation, actual integrability and Fubini reduce the integral to the checked C² unit-ball masses. No reproducing-kernel or resolution identity is assumed.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.map_toEuclideanLin_volume` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.map_toEuclideanLin_volume (L : ParameterMatrix) (hL : L.det ≠ 0) : Measure.map (L.toEuclideanLin : TwoComplex → TwoComplex) volume = ENNReal.ofReal ((Complex.normSq L.det)⁻¹) • (volume : Measure TwoComplex)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/MatrixBallMass.lean#L149-L161

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_0f.hex_c5.Def_CVQKD_Resolution_UnitBall
import Definitions.hex_19.hex_a5.Def_CVQKD_Resolution_WeightedMeasure

noncomputable section
/-! Exact determinant-weight mass on the literal complex 2×2 matrix ball.
The column substitution `(z,v) ↦ [z, sqrt(I-zz†)v]` has real fiber Jacobian
`1-‖z‖²` and determinant defect `(1-‖z‖²)(1-‖v‖²)`. Both claims and the domain
bijection are proved below. Ordinary coordinate-volume preservation, actual
integrability and Fubini reduce the integral to the checked C² unit-ball masses.
No reproducing-kernel or resolution identity is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise CVQKD.Resolution
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.map_toEuclideanLin_volume (L : ParameterMatrix) (hL : L.det ≠ 0) :
    Measure.map (L.toEuclideanLin : TwoComplex → TwoComplex) volume =
      ENNReal.ofReal ((Complex.normSq L.det)⁻¹) • (volume : Measure TwoComplex) := by sorry
