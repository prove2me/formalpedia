-- Prove2me | Theorems.hex_a0.hex_a5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GradedDifferentComparison_exists_generator_different
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GradedDifferentComparison.exists_generator_different
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:14:55.807247+00:00
-- url     : https://prove2.me/theorems/a0a531c8-1e29-5681-aeed-824600b887cb
-- title:
--   Graded Different Comparison: exists generator different
-- statement:
--   The Graded Different Comparison construction uses the exists generator different property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GradedDifferentComparison.lean#L33-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GradedDifferentComparison.lean#L33-L90

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GradedDifferentComparison
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped NNReal NumberField Classical
open GlobalTheory.HTLat GlobalTheory.EigenSplit
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GradedDifferentComparison
variable {C : Type} [Field C]
set_option autoImplicit false
open scoped NNReal NumberField Classical
variable {C : Type} [Field C]

theorem GlobalTheory.IndefiniteRowSideFullHecke.GradedDifferentComparison.exists_generator_different {v : Valuation C ℝ≥0} {O : Type}
    [CommRing O] [Algebra O C] (hv : v.Integers O) {E : Type} [Field E] [NumberField E]
    (τ : E →+* C) :
    ∃ δ : O, (differentIdeal ℤ (𝓞 E)).map (_root_.GlobalTheory.HTLat.embO hv τ) =
        Ideal.span {δ} ∧
      v (algebraMap O C δ) = _root_.GlobalTheory.IndefiniteRowSideFullHecke.GradedDifferentComparison.absDifferent v τ ∧
      _root_.GlobalTheory.IndefiniteRowSideFullHecke.GradedDifferentComparison.absDifferent v τ ≠ 0 ∧ _root_.GlobalTheory.IndefiniteRowSideFullHecke.GradedDifferentComparison.absDifferent v τ ≤ 1 := by sorry
