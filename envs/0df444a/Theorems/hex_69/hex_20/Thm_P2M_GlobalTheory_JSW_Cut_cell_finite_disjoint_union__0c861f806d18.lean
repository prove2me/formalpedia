-- Prove2me | Theorems.hex_69.hex_20.Thm_P2M_GlobalTheory_JSW_Cut_cell_finite_disjoint_union__0c861f806d18
-- name    : P2M_GlobalTheory_JSW_Cut_cell_finite_disjoint_union__0c861f806d18
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:19.481921+00:00
-- url     : https://prove2.me/theorems/69204ee9-c653-5f32-bcab-7e07053c58da
-- title:
--   P2 M Global Theory JSW Cut cell finite disjoint union  0c861f806d18: P2 M Global Theory JSW Cut cell finite disjoint union  0c861f806d18
-- statement:
--   The P2 M Global Theory JSW Cut cell finite disjoint union  0c861f806d18 construction uses the P2 M Global Theory JSW Cut cell finite disjoint union  0c861f806d18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDoubleCosetCellFiniteDisjointIUnion.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDoubleCosetCellFiniteDisjointIUnion.lean#L95-L96

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_34.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDoubleCosetCellFiniteDisjointIUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open Pointwise
variable {F : Type} [NormedField F] {n : ℕ}

theorem P2M_GlobalTheory_JSW_Cut_cell_finite_disjoint_union__0c861f806d18 : ∀ {F : Type} [NormedField F] {n : ℕ} (B B' : Subgroup (GL (Fin n) F)), IsCompact (B : Set (GL (Fin n) F)) → IsOpen (B' : Set (GL (Fin n) F)) → B' ≤ B → ∀ h₀ : GL (Fin n) F, ∃ s : Finset (GL (Fin n) F), (∀ x ∈ s, x ∈ GlobalTheory.JSW.Cut.cell h₀ (B : Set (GL (Fin n) F))) ∧ GlobalTheory.JSW.Cut.cell h₀ (B : Set (GL (Fin n) F)) = (⋃ x ∈ s, GlobalTheory.JSW.Cut.cell x (B' : Set (GL (Fin n) F))) ∧ (s : Set (GL (Fin n) F)).PairwiseDisjoint fun x => GlobalTheory.JSW.Cut.cell x (B' : Set (GL (Fin n) F)) := by sorry

alias «GlobalTheory».«JSW».«Cut».«cell_finite_disjoint_union'» := P2M_GlobalTheory_JSW_Cut_cell_finite_disjoint_union__0c861f806d18
