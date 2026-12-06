-- Prove2me | Theorems.hex_a3.hex_e5.Thm_GlobalTheory_Diag_PG_Inhab_inhabited_at_large_scale
-- name    : GlobalTheory.Diag.PG.Inhab.inhabited_at_large_scale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:18:16.125046+00:00
-- url     : https://prove2.me/theorems/a3e5c25d-98c9-54b5-a675-53ece34dd4b7
-- title:
--   Inhab: inhabited at large scale
-- statement:
--   The Inhab construction uses the inhabited at large scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InhabitedAtLargeScale.lean#L489-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InhabitedAtLargeScale.lean#L489-L498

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

theorem GlobalTheory.Diag.PG.Inhab.inhabited_at_large_scale (eps CD CG : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hCD : 0 ≤ CD) (hCG : 0 < CG) :
    (∃ x0 : ℝ, ∀ x, x0 ≤ x → ∃ (m e k : ℕ) (lrd Del : ℝ), Even m ∧ Even k ∧
      RankNums x eps CD m ((2 * 2 ^ e : ℕ) : ℝ) k lrd Del) ∧
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → 1 < x ∧ ∃ (D : D7) (eta : ℝ), D.host.TT.Nonempty ∧ (∃ τ, Top D τ) ∧ (∃ τ, ¬ Top D τ) ∧
      Glob D x eps CD 9 1 ∧ OneScale D x eps eta ∧ Nodes D x eps ∧ Labels D x eps CG := by sorry
