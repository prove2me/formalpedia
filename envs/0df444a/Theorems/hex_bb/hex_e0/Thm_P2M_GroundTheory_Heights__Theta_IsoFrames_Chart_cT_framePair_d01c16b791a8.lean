-- Prove2me | Theorems.hex_bb.hex_e0.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_framePair_d01c16b791a8
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_framePair_d01c16b791a8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:09:31.953292+00:00
-- url     : https://prove2.me/theorems/bbe0e29a-1ecb-51eb-9a25-e754f384f8d3
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart c T frame Pair d01c16b791a8: P2 M Ground Theory Heights  Theta Iso Frames Chart c T frame Pair d01c16b791a8
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart c T frame Pair d01c16b791a8 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart c T frame Pair d01c16b791a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L95-L97

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open GroundTheory.Heights₂.Theta.IsoFrames.Chart
open Matrix TensorProduct GroundTheory.Automorphic
noncomputable section
variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {R : Type*} [CommRing R] [Algebra K R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
local infixl:70 " ⬝ " => @HMul.hMul _ _ _ instHMulOfFintypeOfMulOfAddCommMonoid
variable {H : Matrix ι ι E}

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_framePair_d01c16b791a8 (hH : IsHermitianFor (conjHom K E) H) {q : ℕ} (X : Matrix ι (Fin p) (R ⊗[K] E))
    (Y : Matrix ι (Fin q) (R ⊗[K] E)) : cT K E R (framePair K E R H X Y) = framePair K E R H Y X := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«cT_framePair» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_framePair_d01c16b791a8
