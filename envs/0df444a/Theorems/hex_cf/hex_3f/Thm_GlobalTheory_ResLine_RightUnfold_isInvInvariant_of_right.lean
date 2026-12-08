-- Prove2me | Theorems.hex_cf.hex_3f.Thm_GlobalTheory_ResLine_RightUnfold_isInvInvariant_of_right
-- name    : GlobalTheory.ResLine.RightUnfold.isInvInvariant_of_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T04:26:06.549519+00:00
-- url     : https://prove2.me/theorems/cf3f4ece-19ca-5fc3-a523-0a0d2f46cda6
-- title:
--   Right Unfold: is Inv Invariant of right
-- statement:
--   The Right Unfold construction uses the is Inv Invariant of right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularAndLintegralUnfoldOfLattice.lean#L35-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnimodularAndLintegralUnfoldOfLattice.lean#L35-L55

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_fd.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLattice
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
open GlobalTheory GlobalTheory.ResLine GlobalTheory.ResLine.RightUnfold

theorem GlobalTheory.ResLine.RightUnfold.isInvInvariant_of_right {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by sorry
