-- Prove2me | Theorems.hex_b5.hex_b9.Thm_GlobalTheory_Survey_NumericBoundConstants_not_pageSupp_min
-- name    : GlobalTheory.Survey.NumericBoundConstants.not_pageSupp_min
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:28.615606+00:00
-- url     : https://prove2.me/theorems/b5b9c444-d4da-5d5a-914f-1a8cdf07121b
-- title:
--   Numeric Bound Constants: not page Supp min
-- statement:
--   The Numeric Bound Constants construction uses the not page Supp min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/PageSupportRows.lean#L154-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/PageSupportRows.lean#L154-L183

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem GlobalTheory.Survey.NumericBoundConstants.not_pageSupp_min {large₂ : SizeData₂ D} {C2 A2 : ℝ} {nW : ℕ} {S : Scal B} {wL : WeightFamilies.Wt D j}
    (hS : S.sW = ((qq D : ℕ) : 𝓞 B.KO) ^ DF wL) :
    (∀ σ : B.KO →+* ℂ, (DF wL : ℝ) / 2 * Real.log (qq D) ≤ Real.log ‖σ (S.sW : B.KO)‖) ∧
      ¬ PageSupp D large₂ B C2 A2 nW S wL := by sorry
