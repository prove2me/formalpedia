-- Prove2me | Theorems.hex_d3.hex_e1.Thm_GlobalTheory_Diag_PG_Inhab_weight_sizes
-- name    : GlobalTheory.Diag.PG.Inhab.weight_sizes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:17:39.537593+00:00
-- url     : https://prove2.me/theorems/d3e15293-9108-58e1-80ea-1483f2977344
-- title:
--   Inhab: weight sizes
-- statement:
--   The Inhab construction uses the weight sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InhabitedAtLargeScale.lean#L249-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InhabitedAtLargeScale.lean#L249-L271

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_5a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOnePrimeElements
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField

theorem GlobalTheory.Diag.PG.Inhab.weight_sizes (x eps : ℝ) (he : 0 < eps) (hx : 1 ≤ x) (hy : 1000 ≤ x ^ (eps / 10))
    (hp : x ^ ((11 : ℝ) / 2) ≤ Real.exp (x ^ (eps / 10))) :
    10 ≤ Real.exp (x ^ (eps / 10)) ∧ Real.exp (x ^ (eps / 10)) * Real.exp (x ^ (eps / 10)) ≤ Real.sqrt (bx x eps) ∧
      Real.sqrt (bx x eps) ≤ bpC x eps / x ∧ bpC x eps ≤ aC x eps ∧ bx x eps ≤ aC x eps ∧
      aC x eps ≤ Real.exp (x ^ (eps / 10)) * bx x eps := by sorry
