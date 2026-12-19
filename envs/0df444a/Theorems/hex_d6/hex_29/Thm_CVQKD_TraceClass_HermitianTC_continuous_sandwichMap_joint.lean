-- Prove2me | Theorems.hex_d6.hex_29.Thm_CVQKD_TraceClass_HermitianTC_continuous_sandwichMap_joint
-- name    : CVQKD.TraceClass.HermitianTC.continuous_sandwichMap_joint
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:31.06011+00:00
-- url     : https://prove2.me/theorems/d629a6b7-ec74-545a-bc3d-4745a67e209f
-- title:
--   continuous sandwich Map joint (TraceClass.TraceNormSandwichContinuity)
-- statement:
--   In the `CVQKD.TraceClass.TraceNormSandwichContinuity` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.TraceClass.HermitianTC.continuous_sandwichMap_joint`) establishes the following result: Joint continuity of retained-register maps and trace-class inputs, in the actual trace norm on both trace-class factors.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.continuous_sandwichMap_joint` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.TraceClass.HermitianTC.continuous_sandwichMap_joint : Continuous (fun p : (H →L[ℂ] G) × HermitianTC H => sandwichMap p.1 p.2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormSandwichContinuity.lean#L190-L194

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity

noncomputable section
/-! Continuity of operator sandwiches in the actual Hermitian trace norm.
Real polarization and the proved sandwich trace-norm bound produce a bounded
bilinear map; no continuity in the weaker ambient operator norm is substituted. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap NormedSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.TraceClass.HermitianTC.continuous_sandwichMap_joint :
    Continuous (fun p : (H →L[ℂ] G) × HermitianTC H => sandwichMap p.1 p.2) := by sorry
