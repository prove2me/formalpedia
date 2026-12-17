-- Prove2me | Theorems.hex_a2.hex_78.Thm_GlobalTheory_UPel_HT_LieLoc_lam_tmul
-- name    : GlobalTheory.UPel.HT.LieLoc.lam_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:55:09.392368+00:00
-- url     : https://prove2.me/theorems/a278bd69-2053-5a14-a125-895b682f1030
-- title:
--   Lie Loc: lam tmul
-- statement:
--   The Lie Loc construction uses the lam tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionOfBasicOpenCover.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorLieConditionOfBasicOpenCover.lean#L22-L23

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_66.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberMorphismEqOfLocal
import Definitions.hex_f1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionOfBasicOpenCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLoc
open scoped TensorProduct
variable {R' O M : Type} [CommRing R'] [CommRing O] [AddCommGroup M] [Module R' M]
  (μ : O →+* Module.End R' M)

theorem GlobalTheory.UPel.HT.LieLoc.lam_tmul (r : R') (c : O) : lam μ (r ⊗ₜ c) = algebraMap R' _ r * μ c := by sorry
