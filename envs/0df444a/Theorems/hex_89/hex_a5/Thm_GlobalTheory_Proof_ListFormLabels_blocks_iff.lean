-- Prove2me | Theorems.hex_89.hex_a5.Thm_GlobalTheory_Proof_ListFormLabels_blocks_iff
-- name    : GlobalTheory.Proof.ListFormLabels.blocks_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:19:25.15969+00:00
-- url     : https://prove2.me/theorems/89a5289d-0f66-5505-bdaa-c79c7ba9e4a7
-- title:
--   List Form Labels: blocks iff
-- statement:
--   The List Form Labels construction uses the blocks iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ListFormLabels.lean#L14-L36

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_BlockRootsCuspidal
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ListFormLabels
open Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.BlockRootsCuspidal

theorem GlobalTheory.Proof.ListFormLabels.blocks_iff {F : Type} [Monoid F] (g : ℕ) (B : Multiset (ℕ × ℕ)) (Rt : Multiset F) :
    (∃ L : List (ℕ × ℕ × Multiset F),
      (L.map fun p => (p.1, p.2.1) : Multiset (ℕ × ℕ)) = B ∧
      (∀ p ∈ L, Multiset.card p.2.2 = p.1 ∧ p.2.2.map (fun x => x ^ g) = p.2.2) ∧
      Rt = (L.map fun p => p.2.1 • p.2.2).sum) ↔ IsBlockRoots g B Rt := by sorry
