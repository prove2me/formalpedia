-- Prove2me | Theorems.hex_b6.hex_cf.Thm_GlobalTheory_KZ_DictHk_cancel_right
-- name    : GlobalTheory.KZ.DictHk.cancel_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:17:22.080809+00:00
-- url     : https://prove2.me/theorems/b6cfef9e-efc1-5e54-8cb8-f5db294aedf8
-- title:
--   Dict Hk: cancel right
-- statement:
--   The Dict Hk construction uses the cancel right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumPotentialsCocycleEq.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumPotentialsCocycleEq.lean#L23-L26

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DehomogeniseBinaryPolyHomogeneousEquivSlashStatement
import Definitions.hex_ed.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeSumPotentialsCocycleEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.DictHk

theorem GlobalTheory.KZ.DictHk.cancel_right {Γ : Subgroup SL(2, ℤ)} {A B : Matrix (Fin 2) (Fin 2) ℤ} (a : Γ)
    (h : A * GlobalTheory.HeckeFamilyMatrices.mat a = B * GlobalTheory.HeckeFamilyMatrices.mat a) : A = B := by sorry
