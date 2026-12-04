-- Prove2me | Theorems.hex_84.hex_53.Thm_GlobalTheory_LeviCut_GridProof_keeps_rows_pair
-- name    : GlobalTheory.LeviCut.GridProof.keeps_rows_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:22:11.191897+00:00
-- url     : https://prove2.me/theorems/8453a59b-e813-54a8-a26c-d0f4538de9b8
-- title:
--   Grid Proof: keeps rows pair
-- statement:
--   The Grid Proof construction uses the keeps rows pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L205-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L205-L227

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}

theorem GlobalTheory.LeviCut.GridProof.keeps_rows_pair {P : W → Prop} (A B : ℕ → Module.End ℚ W) :
    ∀ n s, (∀ j, s ≤ j → j < s + n → Keeps P (A j * B j)) →
      (∀ j j', s ≤ j → j < s + n → s ≤ j' → j' < s + n → j ≠ j' → Commute (A j') (B j)) →
      Keeps P (((List.range' s n).map A).prod * ((List.range' s n).map B).prod) := by sorry
