-- Prove2me | Theorems.hex_7d.hex_ea.Thm_CVQKD_Discrete_OpticalTilt_push
-- name    : CVQKD.Discrete.OpticalTilt.push
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:45:10.543957+00:00
-- url     : https://prove2.me/theorems/7deaf237-345f-5c63-a16d-a6dca0ce6ae2
-- title:
--   push (Discrete.Protocol.TiltMeasure)
-- statement:
--   In the `CVQKD.Discrete.Protocol.TiltMeasure` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.OpticalTilt.push`) establishes the formalized property **push** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Jacobian on the actual matrix space, including the fourth power in the invariant density. The image may leave the cutoff.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 7 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.OpticalTilt.push` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.OpticalTilt.push {n : ℕ} (hn : 4 ≤ n) {S : Set ParameterMatrix} (hS : MeasurableSet S) (hin : S ⊆ matrixBall) : (((manuscriptMeasure n).restrict S).withDensity (fun X => (T.j X : ℝ≥0∞))).map T.F ≤ manuscriptMeasure n`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/TiltMeasure.lean#L137-L164

import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_06.hex_15.Def_CVQKD_Discrete_Protocol_TiltGeometry
import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
/-! Jacobian on the actual matrix space, including the fourth power in
the invariant density. The image may leave the cutoff. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable (T : OpticalTilt)

theorem CVQKD.Discrete.OpticalTilt.push {n : ℕ} (hn : 4 ≤ n) {S : Set ParameterMatrix}
    (hS : MeasurableSet S) (hin : S ⊆ matrixBall) :
    (((manuscriptMeasure n).restrict S).withDensity
      (fun X => (T.j X : ℝ≥0∞))).map T.F ≤ manuscriptMeasure n := by sorry
