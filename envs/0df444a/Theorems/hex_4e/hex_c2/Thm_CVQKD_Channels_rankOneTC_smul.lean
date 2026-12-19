-- Prove2me | Theorems.hex_4e.hex_c2.Thm_CVQKD_Channels_rankOneTC_smul
-- name    : CVQKD.Channels.rankOneTC_smul
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:30.801895+00:00
-- url     : https://prove2.me/theorems/4ec2877e-34ec-5e51-a8c2-42e3aa6624d0
-- title:
--   rank One TC smul (Channels.Algebra)
-- statement:
--   In the `CVQKD.Channels.Algebra` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Channels.rankOneTC_smul`) establishes the formalized property **rank One TC smul** within the block-channel models for arbitrary separable adversarial quantum systems framework.
--
--   Module context: Narrow finite algebra and auxiliary bounds for the direct source action.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Channels.rankOneTC_smul` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Channels.rankOneTC_smul (c d : ℂ) (x y : H) : rankOneTC (c • x) (d • y) = (c * conj d) • rankOneTC x y`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Channels/Algebra.lean#L15-L23

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section
/-! Narrow finite algebra and auxiliary bounds for the direct source action. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
open CVQKD
open CVQKD.Channels
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
omit [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.Channels.rankOneTC_smul (c d : ℂ) (x y : H) :
    rankOneTC (c • x) (d • y) = (c * conj d) • rankOneTC x y := by sorry
