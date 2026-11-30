-- Prove2me | Theorems.hex_c6.hex_56.Thm_GlobalTheory_KZ_BettiB_Add_exp_val_add
-- name    : GlobalTheory.KZ.BettiB.Add.exp_val_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:16.933024+00:00
-- url     : https://prove2.me/theorems/c656f21c-2f70-44c3-b270-dc81d3235293
-- title:
--   Add: exp val add
-- statement:
--   The Add construction uses the exp val add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BettiKummerRelationPadicAdd.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BettiKummerRelationPadicAdd.lean#L22-L38

import Mathlib
import Definitions.hex_91.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HsCodiscreteNeBot
import Definitions.hex_42.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiKummerRelationPadicAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.BettiB
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.BettiB GlobalTheory.KZ.BettiB.Add

theorem GlobalTheory.KZ.BettiB.Add.exp_val_add (l n : ℕ) [Fact l.Prime] (x y : ZMod (l ^ n)) :
    Complex.exp (2 * Real.pi * Complex.I * (((x + y).val : ℕ) : ℂ) / ((l : ℂ) ^ n)) =
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / ((l : ℂ) ^ n)) *
        Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / ((l : ℂ) ^ n)) := by sorry
