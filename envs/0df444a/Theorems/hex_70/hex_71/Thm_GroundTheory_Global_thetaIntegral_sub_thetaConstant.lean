-- Prove2me | Theorems.hex_70.hex_71.Thm_GroundTheory_Global_thetaIntegral_sub_thetaConstant
-- name    : GroundTheory.Global.thetaIntegral_sub_thetaConstant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:53:50.123719+00:00
-- url     : https://prove2.me/theorems/70717756-5cb1-5414-b7bb-f597ecc18c66
-- title:
--   Global: theta Integral sub theta Constant
-- statement:
--   The Global construction uses the theta Integral sub theta Constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateThetaDecay.lean#L298-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateThetaDecay.lean#L298-L307

import Mathlib
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.thetaIntegral_sub_thetaConstant (w : InfinitePlace K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) (χ : HeckeCharacter K) (t : {r : ℝ // 0 < r}) :
    thetaIntegral w F χ t - thetaConstant F χ =
      ∫ u in normOneFundamentalDomain K, (adelicTheta F (moduleSection w t * (u : IdeleGroup K)) -
        F 0) * (χ.toIdele (u : IdeleGroup K) : ℂ) ∂normOneMeasure K := by sorry
