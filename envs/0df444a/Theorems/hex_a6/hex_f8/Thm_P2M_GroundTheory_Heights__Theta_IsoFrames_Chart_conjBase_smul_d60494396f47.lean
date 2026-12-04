-- Prove2me | Theorems.hex_a6.hex_f8.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_smul_d60494396f47
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_smul_d60494396f47
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:09:57.967042+00:00
-- url     : https://prove2.me/theorems/a6f8538b-4aa8-504b-a823-9c20d7dfe59f
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames Chart conj Base smul d60494396f47: P2 M Ground Theory Heights  Theta Iso Frames Chart conj Base smul d60494396f47
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames Chart conj Base smul d60494396f47 construction uses the P2 M Ground Theory Heights  Theta Iso Frames Chart conj Base smul d60494396f47 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/FramePairAddRight.lean#L33-L37

import Mathlib
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
import Definitions.hex_66.hex_f3.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_FramePairAddRight
import Theorems.hex_08.hex_10.Thm_GroundTheory_Automorphic_conjBase_smul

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

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_smul_d60494396f47 (c : K) (z : (R ⊗[K] E)) : conjBase K E R (c • z) = c • conjBase K E R z := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«Chart».«conjBase_smul» := P2M_GroundTheory_Heights__Theta_IsoFrames_Chart_conjBase_smul_d60494396f47
