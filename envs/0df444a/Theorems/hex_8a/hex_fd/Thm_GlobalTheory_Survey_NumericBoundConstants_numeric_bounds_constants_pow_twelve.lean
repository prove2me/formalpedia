-- Prove2me | Theorems.hex_8a.hex_fd.Thm_GlobalTheory_Survey_NumericBoundConstants_numeric_bounds_constants_pow_twelve
-- name    : GlobalTheory.Survey.NumericBoundConstants.numeric_bounds_constants_pow_twelve
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:21:10.766237+00:00
-- url     : https://prove2.me/theorems/8afd04a5-0e07-5186-8611-430a24005d0c
-- title:
--   Numeric Bound Constants: numeric bounds constants pow twelve
-- statement:
--   The Numeric Bound Constants construction uses the numeric bounds constants pow twelve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/PageSupportRows.lean#L81-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/PageSupportRows.lean#L81-L118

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

theorem GlobalTheory.Survey.NumericBoundConstants.numeric_bounds_constants_pow_twelve (f m r n Z C : ℝ) (hf : 1 ≤ f) (hm : 1 ≤ m) (hr : 1 ≤ r) (hn0 : 0 ≤ n) (hm4 : m ^ 4 ≤ f) (hZ : f * r ≤ Z)
    (hZ0 : 1000 ≤ Z) (hC : 1 ≤ C) (hn : n ≤ C * Z ^ 4) :
    16200 * Real.pi * n * m ^ 4 * (2 * f * m) ^ 4 ≤ C * Z ^ 12 ∧
    (2 * f * m) ^ 4 * n + 2 * (2 * f * m) ^ 3 ≤ C * Z ^ 12 ∧ r * (2 * f * m) ^ 3 ≤ C * Z ^ 12 := by sorry
