-- Prove2me | Theorems.hex_89.hex_a9.Thm_GlobalTheory_ResLine_LowerAverage_countable_subgroupOf
-- name    : GlobalTheory.ResLine.LowerAverage.countable_subgroupOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:04:25.375852+00:00
-- url     : https://prove2.me/theorems/89a90ce9-6fdc-5fdb-8e9d-e4664be96a08
-- title:
--   Lower Average: countable subgroup Of
-- statement:
--   The Lower Average construction uses the countable subgroup Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectAverageIndicatorLowerBound.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectAverageIndicatorLowerBound.lean#L9-L14

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_fd.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLattice
import Definitions.hex_1c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectAverageIndicatorLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.ResLine
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.ResLine GlobalTheory.ResLine.LowerAverage

theorem GlobalTheory.ResLine.LowerAverage.countable_subgroupOf {G : Type} [Group G] (Λ N : Subgroup G) [Countable Λ] :
    Countable (Λ.subgroupOf N) := by sorry
