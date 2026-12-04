-- Prove2me | Theorems.hex_af.hex_72.Thm_GlobalTheory_T_unipotentDoubleCosetCell_finite_disjoint_iUnion
-- name    : GlobalTheory.T.unipotentDoubleCosetCell_finite_disjoint_iUnion
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:47:33.394123+00:00
-- url     : https://prove2.me/theorems/af72afc0-fef3-5d63-b3bf-0048180bda3b
-- title:
--   T: unipotent Double Coset Cell finite disjoint i Union
-- statement:
--   The T construction uses the unipotent Double Coset Cell finite disjoint i Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDoubleCosetCellFiniteDisjointIUnionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDoubleCosetCellFiniteDisjointIUnionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_34.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDoubleCosetCellFiniteDisjointIUnion
import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDoubleCosetCellFiniteDisjointIUnionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotentDoubleCosetCell_finite_disjoint_iUnion : ∀ {F : Type} [NormedField F] {n : ℕ} (B B' : Subgroup (GL (Fin n) F)), IsCompact (B : Set (GL (Fin n) F)) → IsOpen (B' : Set (GL (Fin n) F)) → B' ≤ B → ∀ h₀ : GL (Fin n) F, ∃ s : Finset (GL (Fin n) F), (∀ x ∈ s, x ∈ GlobalTheory.JSW.Cut.cell h₀ (B : Set (GL (Fin n) F))) ∧ GlobalTheory.JSW.Cut.cell h₀ (B : Set (GL (Fin n) F)) = (⋃ x ∈ s, GlobalTheory.JSW.Cut.cell x (B' : Set (GL (Fin n) F))) ∧ (s : Set (GL (Fin n) F)).PairwiseDisjoint fun x => GlobalTheory.JSW.Cut.cell x (B' : Set (GL (Fin n) F)) := by sorry
