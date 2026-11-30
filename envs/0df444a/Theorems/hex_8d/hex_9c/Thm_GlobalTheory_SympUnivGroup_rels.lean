-- Prove2me | Theorems.hex_8d.hex_9c.Thm_GlobalTheory_SympUnivGroup_rels
-- name    : GlobalTheory.SympUnivGroup.rels
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:47:36.839976+00:00
-- url     : https://prove2.me/theorems/8d9cc41d-776b-4f6c-a932-ce932de9ae52
-- title:
--   Symp Univ Group: rels
-- statement:
--   The Symp Univ Group construction uses the rels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean#L68-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelActionIsMulAction.lean#L68-L78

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

theorem GlobalTheory.SympUnivGroup.rels (γ : Sp g) :
    (cx γ.mat.toBlocks₁₁)ᵀ * cx γ.mat.toBlocks₂₁ = (cx γ.mat.toBlocks₂₁)ᵀ * cx γ.mat.toBlocks₁₁ ∧
    (cx γ.mat.toBlocks₁₂)ᵀ * cx γ.mat.toBlocks₂₂ = (cx γ.mat.toBlocks₂₂)ᵀ * cx γ.mat.toBlocks₁₂ ∧
    (cx γ.mat.toBlocks₁₁)ᵀ * cx γ.mat.toBlocks₂₂ - (cx γ.mat.toBlocks₂₁)ᵀ * cx γ.mat.toBlocks₁₂ = 1 := by sorry
