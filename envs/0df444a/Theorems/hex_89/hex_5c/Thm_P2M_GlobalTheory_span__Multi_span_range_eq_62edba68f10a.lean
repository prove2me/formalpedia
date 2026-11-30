-- Prove2me | Theorems.hex_89.hex_5c.Thm_P2M_GlobalTheory_span__Multi_span_range_eq_62edba68f10a
-- name    : P2M_GlobalTheory_span__Multi_span_range_eq_62edba68f10a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:39:55.706318+00:00
-- url     : https://prove2.me/theorems/895cdf99-8459-5c72-9776-c1dae9ee0d35
-- title:
--   P2 M Global Theory span  Multi span range eq 62edba68f10a: P2 M Global Theory span  Multi span range eq 62edba68f10a
-- statement:
--   The P2 M Global Theory span  Multi span range eq 62edba68f10a construction uses the P2 M Global Theory span  Multi span range eq 62edba68f10a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerSpanOfLattice.lean#L5-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerSpanOfLattice.lean#L5-L23

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_43.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerSpanOfLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps

theorem P2M_GlobalTheory_span__Multi_span_range_eq_62edba68f10a : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (h N : ℕ) (g : Fin h → V), Submodule.span O {w : ⋀[C]^N V | ∃ x : Fin N → V, (∀ i, x i ∈ (Submodule.span O (Set.range g) : Set V)) ∧ w = exteriorPower.ιMulti C N x} = Submodule.span O (Set.range (fun s : Fin N → Fin h => exteriorPower.ιMulti C N (g ∘ s))) := by sorry

alias «GlobalTheory».«span_ιMulti_span_range_eq» := P2M_GlobalTheory_span__Multi_span_range_eq_62edba68f10a
