-- Prove2me | Theorems.hex_b1.hex_28.Thm_GlobalTheory_KZ_DictHk_mat_mul_inv
-- name    : GlobalTheory.KZ.DictHk.mat_mul_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:16:56.126132+00:00
-- url     : https://prove2.me/theorems/b1282fb3-e507-55a3-92b5-1ed73b214c32
-- title:
--   Dict Hk: mat mul inv
-- statement:
--   The Dict Hk construction uses the mat mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumPotentialsCocycleEq.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeSumPotentialsCocycleEq.lean#L17-L19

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

theorem GlobalTheory.KZ.DictHk.mat_mul_inv {Γ : Subgroup SL(2, ℤ)} (a : Γ) :
    GlobalTheory.HeckeFamilyMatrices.mat a * GlobalTheory.HeckeFamilyMatrices.mat ((a⁻¹ : Γ) : SL(2, ℤ)) = 1 := by sorry
