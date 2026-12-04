-- Prove2me | Theorems.hex_49.hex_cb.Thm_GlobalTheory_LeviCut_GridProof_keeps_grid_pair
-- name    : GlobalTheory.LeviCut.GridProof.keeps_grid_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:36:47.771961+00:00
-- url     : https://prove2.me/theorems/49cbd3f6-326e-5ff1-8e70-47fa11889abb
-- title:
--   Grid Proof: keeps grid pair
-- statement:
--   The Grid Proof construction uses the keeps grid pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L190-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L190-L203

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

theorem GlobalTheory.LeviCut.GridProof.keeps_grid_pair {P : W → Prop} (g : ℕ → Module.End ℚ W) (k : ℕ) (hpair : Keeps P (g (k + 1) * g k)) :
    ∀ n, k + 2 ≤ n → (∀ m < n, m ≠ k → m ≠ k + 1 → Keeps P (g m)) →
      Keeps P ((List.range n).reverse.map g).prod := by sorry
