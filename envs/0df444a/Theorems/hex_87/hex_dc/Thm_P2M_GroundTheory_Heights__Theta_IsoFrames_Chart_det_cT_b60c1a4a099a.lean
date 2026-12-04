-- Prove2me | Theorems.hex_87.hex_dc.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_det_cT_b60c1a4a099a
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_det_cT_b60c1a4a099a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:09:28.747519+00:00
-- url     : https://prove2.me/theorems/87dc493d-7c96-5352-9352-0211b80b8e63
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart det c T b60c1a4a099a: P2 M Ground Theory Heights  Theta Iso Frames Chart det c T b60c1a4a099a
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart det c T b60c1a4a099a construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart det c T b60c1a4a099a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L70-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L70-L72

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_det_cT_b60c1a4a099a {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m (R ⊗[K] E)) :
    (cT K E R M).det = conjBase K E R M.det := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«det_cT» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_det_cT_b60c1a4a099a
