-- Prove2me | Theorems.hex_c4.hex_28.Thm_GlobalTheory_T_diamondOperatorOfMatrix_cuspForm_gamma1InterGamma0
-- name    : GlobalTheory.T.diamondOperatorOfMatrix_cuspForm_gamma1InterGamma0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:17:43.060423+00:00
-- url     : https://prove2.me/theorems/c42800b4-b2cf-53e0-9f60-eda8c9506528
-- title:
--   T: diamond Operator Of Matrix cusp Form gamma1 Inter Gamma0
-- statement:
--   The T construction uses the diamond Operator Of Matrix cusp Form gamma1 Inter Gamma0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement.lean#L7-L8

import Mathlib
import Definitions.hex_f2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCuspFormGamma1InterGamma0Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.diamondOperatorOfMatrix_cuspForm_gamma1InterGamma0 : ∀ (N l : ℕ) (k d : ℤ) (σ : SL(2, ℤ)), 0 < N → GlobalTheory.Hk.IsDia N l d σ → ∀ f : CuspForm (GlobalTheory.Hk.lev N l) k, ∃ g : CuspForm (GlobalTheory.Hk.lev N l) k, ⇑g = GlobalTheory.Hk.dia k σ ⇑f := by sorry
