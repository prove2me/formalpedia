-- Prove2me | Theorems.hex_ae.hex_f5.Thm_GlobalTheory_Hk_coef_heckeT
-- name    : GlobalTheory.Hk.coef_heckeT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:34:24.055555+00:00
-- url     : https://prove2.me/theorems/aef5913f-8617-5a86-8201-1fa28abcad73
-- title:
--   Hk: coef hecke T
-- statement:
--   The Hk construction uses the coef hecke T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionCoeffHeckeTOperatorGamma1InterGamma0.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionCoeffHeckeTOperatorGamma1InterGamma0.lean#L14-L38

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffPeriodOneEqOfHasSumStatement
import Definitions.hex_75.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGamStatement
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1InterGamma0ModularFormHasSumQExpansionStatement
import Definitions.hex_0e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeUOperatorExplicitStatement
import Definitions.hex_34.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeVOperatorExplicitStatement
import Definitions.hex_cb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffHeckeTOperatorGamma1InterGamma0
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

theorem GlobalTheory.Hk.coef_heckeT : ∀ (N l q : ℕ) (k : ℤ) (σ : SL(2, ℤ)), 0 < N → q.Prime → ¬ q ∣ N * l →
    GlobalTheory.Hk.IsDia N l q σ → ∀ (f : ModularForm (GlobalTheory.Hk.lev N l) k) (n : ℕ),
    GlobalTheory.Hk.coef (GlobalTheory.Hk.heckeT k q σ ⇑f) n = GlobalTheory.Hk.coef ⇑f (q * n) +
      (q : ℂ) ^ (k - 1) * (if q ∣ n then GlobalTheory.Hk.coef (GlobalTheory.Hk.dia k σ ⇑f) (n / q) else 0) := by sorry
