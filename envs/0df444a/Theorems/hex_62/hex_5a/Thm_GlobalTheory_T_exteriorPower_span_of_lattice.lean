-- Prove2me | Theorems.hex_62.hex_5a.Thm_GlobalTheory_T_exteriorPower_span_of_lattice
-- name    : GlobalTheory.T.exteriorPower_span_of_lattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:26:50.998943+00:00
-- url     : https://prove2.me/theorems/625ab862-59d7-4469-9e0b-a29c0f4bc3c0
-- title:
--   T: exterior Power span of lattice
-- statement:
--   The T construction uses the exterior Power span of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerSpanOfLatticeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerSpanOfLatticeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_43.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerSpanOfLattice
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_48.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerSpanOfLatticeStatement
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

theorem GlobalTheory.T.exteriorPower_span_of_lattice : ∀ (C : Type) [Field C] (O : Type) [CommRing O] [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] (h N : ℕ) (g : Fin h → V), Submodule.span O {w : ⋀[C]^N V | ∃ x : Fin N → V, (∀ i, x i ∈ (Submodule.span O (Set.range g) : Set V)) ∧ w = exteriorPower.ιMulti C N x} = Submodule.span O (Set.range (fun s : Fin N → Fin h => exteriorPower.ιMulti C N (g ∘ s))) := by sorry
