-- Prove2me | Theorems.hex_b8.hex_25.Thm_GlobalTheory_T_exteriorPower_top_finrank_one
-- name    : GlobalTheory.T.exteriorPower_top_finrank_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:26:39.013848+00:00
-- url     : https://prove2.me/theorems/b82574a6-4cca-4e82-bf1e-0e2a8d169ca1
-- title:
--   T: exterior Power top finrank one
-- statement:
--   The T construction uses the exterior Power top finrank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerTopFinrankOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorPowerTopFinrankOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_93.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTopFinrankOne
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTopFinrankOneStatement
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

theorem GlobalTheory.T.exteriorPower_top_finrank_one : ∀ (C : Type) [Field C] (V : Type) [AddCommGroup V] [Module C V] (h N : ℕ) (g : Fin h → V), Submodule.span C (Set.range g) = ⊤ → Module.finrank C V = N → Module.finrank C (⋀[C]^N V) = 1 ∧ ∃ s : Fin N → Fin h, exteriorPower.ιMulti C N (g ∘ s) ≠ 0 := by sorry
