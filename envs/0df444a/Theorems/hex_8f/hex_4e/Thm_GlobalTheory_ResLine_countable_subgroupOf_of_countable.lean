-- Prove2me | Theorems.hex_8f.hex_4e.Thm_GlobalTheory_ResLine_countable_subgroupOf_of_countable
-- name    : GlobalTheory.ResLine.countable_subgroupOf_of_countable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:08:36.398119+00:00
-- url     : https://prove2.me/theorems/8f4e09da-d2ec-51c5-9fb3-6f11c67e80a3
-- title:
--   Res Line: countable subgroup Of of countable
-- statement:
--   The Res Line construction uses the countable subgroup Of of countable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralTwoStepUnfoldingSemidirectLattice.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralTwoStepUnfoldingSemidirectLattice.lean#L11-L15

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLatticeStatement
import Definitions.hex_23.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralConjEqOfSemidirectLatticeDatumStatement
import Definitions.hex_57.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTwoStepUnfoldingSemidirectLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal
open GlobalTheory GlobalTheory.ResLine

theorem GlobalTheory.ResLine.countable_subgroupOf_of_countable {G : Type} [Group G] (Λ M : Subgroup G) [Countable Λ] :
    Countable (Λ.subgroupOf M) := by sorry
