-- Prove2me | Theorems.hex_d6.hex_21.Thm_GlobalTheory_T_exists_spanning_image_lattice
-- name    : GlobalTheory.T.exists_spanning_image_lattice
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:11:31.804917+00:00
-- url     : https://prove2.me/theorems/d62140dd-2e6c-44e1-b47b-ca39b0bc2d98
-- title:
--   T: exists spanning image lattice
-- statement:
--   The T construction uses the exists spanning image lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpanningImageLatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSpanningImageLatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningImageLattice
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_99.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningImageLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_spanning_image_lattice : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (h : ℕ) (π : (Fin h → C) →ₗ[C] V), Function.Surjective π → ∃ g : Fin h → V, Submodule.span C (Set.range g) = ⊤ ∧ Set.range (fun t : Fin h → O => π (fun i => algebraMap O C (t i))) = (Submodule.span O (Set.range g) : Set V) := by sorry
