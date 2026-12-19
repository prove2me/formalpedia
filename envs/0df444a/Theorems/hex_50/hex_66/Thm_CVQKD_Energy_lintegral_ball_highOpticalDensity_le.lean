-- Prove2me | Theorems.hex_50.hex_66.Thm_CVQKD_Energy_lintegral_ball_highOpticalDensity_le
-- name    : CVQKD.Energy.lintegral_ball_highOpticalDensity_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:25.028491+00:00
-- url     : https://prove2.me/theorems/506684b7-477f-560e-8fec-177745b8dff5
-- title:
--   lintegral ball high Optical Density le (Energy.RetainedBall)
-- statement:
--   In the `CVQKD.Energy.RetainedBall` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Energy.lintegral_ball_highOpticalDensity_le`) establishes the formalized property **lintegral ball high Optical Density le** within the energy-test moment and radial-ball tail estimates framework.
--
--   Module context: The actual ball estimate with an unrestricted separable retained system. Two nonnegative Tonelli expansions lift the full ambient operator bound, first through Eve coordinates and then through trace-class square-root columns.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 4, importing 10 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Energy.lintegral_ball_highOpticalDensity_le` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Energy.lintegral_ball_highOpticalDensity_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R) {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) : (∫⁻ α in amplitudeBall M R, ENNReal.ofReal (realTrace (opticalDensity (sandwichMap (1 - evePhotonCutoff K) T) α)) ∂opticalMeasure M) ≤ ENNReal.ofReal (photonBallTail (Fintype.card M) (K + 1) R) * ENNReal.ofReal (realTrace T)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Energy/RetainedBall.lean#L96-L131

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section
/-! The actual ball estimate with an unrestricted separable retained system.
Two nonnegative Tonelli expansions lift the full ambient operator bound,
first through Eve coordinates and then through trace-class square-root columns. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.Energy.lintegral_ball_highOpticalDensity_le (K : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {T : HermitianTC (EveSpace (Occupation M) E)} (hT : Positive T) :
    (∫⁻ α in amplitudeBall M R, ENNReal.ofReal (realTrace
      (opticalDensity (sandwichMap (1 - evePhotonCutoff K) T) α)) ∂opticalMeasure M) ≤
      ENNReal.ofReal (photonBallTail (Fintype.card M) (K + 1) R) *
        ENNReal.ofReal (realTrace T) := by sorry
