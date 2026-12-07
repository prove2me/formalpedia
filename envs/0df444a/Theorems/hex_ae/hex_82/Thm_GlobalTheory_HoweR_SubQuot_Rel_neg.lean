-- Prove2me | Theorems.hex_ae.hex_82.Thm_GlobalTheory_HoweR_SubQuot_Rel_neg
-- name    : GlobalTheory.HoweR.SubQuot.Rel.neg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:13:16.976216+00:00
-- url     : https://prove2.me/theorems/ae8297ba-0396-5ef9-b9b1-f5a607d5d9bb
-- title:
--   Rel: neg
-- statement:
--   The Rel construction uses the neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedHighestWeightVectorQuadraticSubquot.lean#L98-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedHighestWeightVectorQuadraticSubquot.lean#L98-L104

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_ec.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPieceBoundedWeightsOfQuadraticStatement
import Definitions.hex_8b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHWOfFd
import Definitions.hex_19.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHighestWeightLiftModStableSubspaceStatement
import Definitions.hex_53.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameBlockIffIsLeft
import Definitions.hex_dd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockUnitaryFiniteSubspaceComapInjectiveIntertStatement
import Definitions.hex_48.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyBlockUnitaryOfISupIntertwinerRangeStatement
import Definitions.hex_96.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemISupInfWeightSubmoduleOfDiagonalStable
import Definitions.hex_2f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedHighestWeightVectorQuadraticSubquot
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_IwahoriInj_Deep_neg
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
noncomputable section
open GlobalTheory GlobalTheory.HoweR GlobalTheory.HoweR.SubQuot
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (N N' : Submodule ℂ V)
variable {N N'}

theorem GlobalTheory.HoweR.SubQuot.Rel.neg {T : Module.End ℂ V} {T' : Module.End ℂ (N' ⧸ below N N')} (h : Rel N N' T T') :
    Rel N N' (-T) (-T') := by sorry
