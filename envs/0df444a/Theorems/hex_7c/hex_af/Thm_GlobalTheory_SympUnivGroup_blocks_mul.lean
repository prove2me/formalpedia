-- Prove2me | Theorems.hex_7c.hex_af.Thm_GlobalTheory_SympUnivGroup_blocks_mul
-- name    : GlobalTheory.SympUnivGroup.blocks_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:47:41.561168+00:00
-- url     : https://prove2.me/theorems/7cafc9ff-9a23-4571-b32e-50b4179fe6e0
-- title:
--   Symp Univ Group: blocks mul
-- statement:
--   The Symp Univ Group construction uses the blocks mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean#L183-L190

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}

theorem GlobalTheory.SympUnivGroup.blocks_mul (γ γ' : Sp g) :
    (γ * γ').mat.toBlocks₁₁ = γ.mat.toBlocks₁₁ * γ'.mat.toBlocks₁₁ + γ.mat.toBlocks₁₂ * γ'.mat.toBlocks₂₁ ∧
    (γ * γ').mat.toBlocks₁₂ = γ.mat.toBlocks₁₁ * γ'.mat.toBlocks₁₂ + γ.mat.toBlocks₁₂ * γ'.mat.toBlocks₂₂ ∧
    (γ * γ').mat.toBlocks₂₁ = γ.mat.toBlocks₂₁ * γ'.mat.toBlocks₁₁ + γ.mat.toBlocks₂₂ * γ'.mat.toBlocks₂₁ ∧
    (γ * γ').mat.toBlocks₂₂ = γ.mat.toBlocks₂₁ * γ'.mat.toBlocks₁₂ + γ.mat.toBlocks₂₂ * γ'.mat.toBlocks₂₂ := by sorry
