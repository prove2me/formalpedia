-- Prove2me | Theorems.hex_c4.hex_5f.Thm_CVQKD_Discrete_OpticalTilt_rescale_integral
-- name    : CVQKD.Discrete.OpticalTilt.rescale_integral
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:51:43.877602+00:00
-- url     : https://prove2.me/theorems/c45f4a1c-6bab-5226-9418-773139655469
-- title:
--   rescale integral (Discrete.Protocol.Transport)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Transport` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.OpticalTilt.rescale_integral`) establishes the formalized property **rescale integral** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Transport of the actual weak quadratic form through arbitrary complex coherent superpositions. No mixed-overlap assumptions.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.OpticalTilt.rescale_integral` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.OpticalTilt.rescale_integral (g : Records n → ℝ) : (∫ x : Outcome n, ∫ y : Outcome n, (T.u*T.v)^(2*n) * g (T.rescale (x,y))) = ∫ x : Outcome n, ∫ y : Outcome n, g (x,y)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Transport.lean#L24-L40

import Definitions.hex_8a.hex_b3.Def_CVQKD_Discrete_Protocol_TiltMeasure
import Definitions.hex_e2.hex_6e.Def_CVQKD_Discrete_Protocol_Transform
import Definitions.hex_e6.hex_ae.Def_CVQKD_Discrete_Protocol_Transport
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Transport of the actual weak quadratic form through arbitrary complex
coherent superpositions. No mixed-overlap assumptions. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate InnerProductSpace ENNReal NNReal
  CVQKD.Resolution Matrix.Norms.Elementwise Topology Classical
open MeasureTheory Set Matrix Filter
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.VirtualSymmetry CVQKD.Operator
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} (T : OpticalTilt)
open CVQKD.Parallel.SourceReplacement

theorem CVQKD.Discrete.OpticalTilt.rescale_integral (g : Records n → ℝ) :
    (∫ x : Outcome n, ∫ y : Outcome n, (T.u*T.v)^(2*n) * g (T.rescale (x,y))) =
      ∫ x : Outcome n, ∫ y : Outcome n, g (x,y) := by sorry
