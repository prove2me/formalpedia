-- Prove2me | Theorems.hex_51.hex_84.Thm_GlobalTheory_T_diamondOperatorOfMatrix_modularForm_gamma1InterGamma0
-- name    : GlobalTheory.T.diamondOperatorOfMatrix_modularForm_gamma1InterGamma0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:17:11.304972+00:00
-- url     : https://prove2.me/theorems/5184ab22-7c98-5e41-9761-9858ae41156c
-- title:
--   T: diamond Operator Of Matrix modular Form gamma1 Inter Gamma0
-- statement:
--   The T construction uses the diamond Operator Of Matrix modular Form gamma1 Inter Gamma0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixModularFormGamma1InterGamStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixModularFormGamma1InterGamStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c9.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGam
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_75.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGamStatement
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

theorem GlobalTheory.T.diamondOperatorOfMatrix_modularForm_gamma1InterGamma0 : ∀ (N l : ℕ) (k d : ℤ) (σ : SL(2, ℤ)), 0 < N → GlobalTheory.Hk.IsDia N l d σ → ∀ f : ModularForm (GlobalTheory.Hk.lev N l) k, ∃ g : ModularForm (GlobalTheory.Hk.lev N l) k, ⇑g = GlobalTheory.Hk.dia k σ ⇑f := by sorry
