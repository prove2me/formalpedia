-- Prove2me | Theorems.hex_90.hex_ff.Thm_GlobalTheory_ResLine_LowerAverage_right_of_closed
-- name    : GlobalTheory.ResLine.LowerAverage.right_of_closed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:08:00.214401+00:00
-- url     : https://prove2.me/theorems/90ff1204-0036-50ee-9349-bba5b60e14ed
-- title:
--   Lower Average: right of closed
-- statement:
--   The Lower Average construction uses the right of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectAverageIndicatorLowerBound.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectAverageIndicatorLowerBound.lean#L16-L24

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_fd.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLattice
import Definitions.hex_1c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectAverageIndicatorLowerBound
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin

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

theorem GlobalTheory.ResLine.LowerAverage.right_of_closed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (N Λ : Subgroup G) [Countable Λ] (hN : IsClosed (N : Set G)) (ν : Measure N)
    (hν : ν.IsHaarMeasure) (D : Set N) (hD : IsFundamentalDomain (Λ.subgroupOf N) D ν)
    (hfin : ν D ≠ ⊤) : ν.IsMulRightInvariant := by sorry
