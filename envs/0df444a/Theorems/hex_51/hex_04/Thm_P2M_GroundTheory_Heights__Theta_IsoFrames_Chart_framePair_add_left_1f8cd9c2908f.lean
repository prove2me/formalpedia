-- Prove2me | Theorems.hex_51.hex_04.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_add_left_1f8cd9c2908f
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_add_left_1f8cd9c2908f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:09:55.569911+00:00
-- url     : https://prove2.me/theorems/51047183-d615-5a59-8bf6-77cbfee7b5c0
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart frame Pair add left 1f8cd9c2908f: P2 M Ground Theory Heights  Theta Iso Frames Chart frame Pair add left 1f8cd9c2908f
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart frame Pair add left 1f8cd9c2908f construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart frame Pair add left 1f8cd9c2908f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L103-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L103-L105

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_add_left_1f8cd9c2908f {q : ℕ} (X X' : Matrix ι (Fin p) (R ⊗[K] E)) (Y : Matrix ι (Fin q) (R ⊗[K] E)) :
    framePair K E R H (X + X') Y = framePair K E R H X Y + framePair K E R H X' Y := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«framePair_add_left» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_framePair_add_left_1f8cd9c2908f
