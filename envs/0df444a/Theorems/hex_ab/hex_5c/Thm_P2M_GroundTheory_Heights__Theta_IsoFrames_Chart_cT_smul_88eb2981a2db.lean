-- Prove2me | Theorems.hex_ab.hex_5c.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_smul_88eb2981a2db
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_smul_88eb2981a2db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:10:28.71935+00:00
-- url     : https://prove2.me/theorems/ab5cac41-6803-5842-bf19-de8c0e10e614
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart c T smul 88eb2981a2db: P2 M Ground Theory Heights  Theta Iso Frames Chart c T smul 88eb2981a2db
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart c T smul 88eb2981a2db construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart c T smul 88eb2981a2db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L65-L68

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_smul_88eb2981a2db {m n : Type*} (c : K) (M : Matrix m n (R ⊗[K] E)) :
    cT K E R (c • M) = c • cT K E R M := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«cT_smul» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_cT_smul_88eb2981a2db
