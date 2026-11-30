-- Prove2me | Theorems.hex_aa.hex_16.Thm_GlobalTheory_Hk_heckeT_comm
-- name    : GlobalTheory.Hk.heckeT_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:10:28.471237+00:00
-- url     : https://prove2.me/theorems/aa16b7f4-7ec8-4c07-acfb-122288714052
-- title:
--   Hk: hecke T comm
-- statement:
--   The Hk construction uses the hecke T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTCoeffFormulaCommDistinctPrimes.lean#L81-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeTCoeffFormulaCommDistinctPrimes.lean#L81-L113

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_d0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGamma1InterGamma0ExtQExpansionCoeffStatement
import Definitions.hex_8a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamondStatement
import Definitions.hex_5e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCongrStatement
import Definitions.hex_75.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixModularFormGamma1InterGamStatement
import Definitions.hex_7d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondOperatorOfMatrixCompMulStatement
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffHeckeTOperatorGamma1InterGamma0Statement
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_e2.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTCoeffFormulaCommDistinctPrimes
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

theorem GlobalTheory.Hk.heckeT_comm : ∀ (N l q r : ℕ) (k : ℤ) (σ τ : SL(2, ℤ)), 0 < N → q.Prime → r.Prime →
    ¬ q ∣ N * l → ¬ r ∣ N * l → GlobalTheory.Hk.IsDia N l q σ → GlobalTheory.Hk.IsDia N l r τ →
    ∀ f : ModularForm (GlobalTheory.Hk.lev N l) k,
      GlobalTheory.Hk.heckeT k q σ (GlobalTheory.Hk.heckeT k r τ ⇑f) = GlobalTheory.Hk.heckeT k r τ (GlobalTheory.Hk.heckeT k q σ ⇑f) := by sorry
