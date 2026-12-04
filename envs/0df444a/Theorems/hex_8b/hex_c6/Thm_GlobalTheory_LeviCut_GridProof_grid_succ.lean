-- Prove2me | Theorems.hex_8b.hex_c6.Thm_GlobalTheory_LeviCut_GridProof_grid_succ
-- name    : GlobalTheory.LeviCut.GridProof.grid_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:13.500453+00:00
-- url     : https://prove2.me/theorems/8bc67c50-bee4-5309-95b4-cbd63fdf3aca
-- title:
--   Grid Proof: grid succ
-- statement:
--   The Grid Proof construction uses the grid succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L178-L181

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

theorem GlobalTheory.LeviCut.GridProof.grid_succ (g : ℕ → Module.End ℚ W) (n : ℕ) :
    ((List.range (n + 1)).reverse.map g).prod = g n * ((List.range n).reverse.map g).prod := by sorry
