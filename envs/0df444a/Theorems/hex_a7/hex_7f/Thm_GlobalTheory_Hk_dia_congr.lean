-- Prove2me | Theorems.hex_a7.hex_7f.Thm_GlobalTheory_Hk_dia_congr
-- name    : GlobalTheory.Hk.dia_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:25:42.468507+00:00
-- url     : https://prove2.me/theorems/a77fd30f-cd91-582e-a6ba-77a0e7ebd8ef
-- title:
--   Hk: dia congr
-- statement:
--   The Hk construction uses the dia congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixCongr.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondOperatorOfMatrixCongr.lean#L9-L18

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_ef.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMulInvMemGamma1InterGamma0LevelStatement
import Definitions.hex_7c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCongr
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
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.dia_congr : ∀ (N l : ℕ) (k d : ℤ) (σ τ : SL(2, ℤ)), 0 < N → GlobalTheory.Hk.IsDia N l d σ →
    GlobalTheory.Hk.IsDia N l d τ → ∀ f : ModularForm (GlobalTheory.Hk.lev N l) k,
    GlobalTheory.Hk.dia k σ ⇑f = GlobalTheory.Hk.dia k τ ⇑f := by sorry
