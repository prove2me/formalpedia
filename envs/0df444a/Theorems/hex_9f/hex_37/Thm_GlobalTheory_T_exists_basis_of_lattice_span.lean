-- Prove2me | Theorems.hex_9f.hex_37.Thm_GlobalTheory_T_exists_basis_of_lattice_span
-- name    : GlobalTheory.T.exists_basis_of_lattice_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:25.593866+00:00
-- url     : https://prove2.me/theorems/9f377faf-aca3-5971-9377-150576bd4996
-- title:
--   T: exists basis of lattice span
-- statement:
--   The T construction uses the exists basis of lattice span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisOfLatticeSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisOfLatticeSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOfLatticeSpan
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_ce.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOfLatticeSpanStatement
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

theorem GlobalTheory.T.exists_basis_of_lattice_span : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (h N : ℕ) (g : Fin h → V), v.Integers O → Submodule.span C (Set.range g) = ⊤ → Module.finrank C V = N → ∃ b : Module.Basis (Fin N) C V, Submodule.span O (Set.range g) = Submodule.span O (Set.range b) := by sorry
