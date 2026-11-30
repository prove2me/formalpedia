-- Prove2me | Theorems.hex_bc.hex_c8.Thm_GlobalTheory_ShellMass_nonneg_of_null
-- name    : GlobalTheory.ShellMass.nonneg_of_null
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:55:20.798817+00:00
-- url     : https://prove2.me/theorems/bcc85f2c-a31c-512f-8dd1-ad0beb1e0c07
-- title:
--   Shell Mass: nonneg of null
-- statement:
--   The Shell Mass construction uses the nonneg of null property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L128-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L128-L138

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.ShellMass.nonneg_of_null {V N : Set (Fin e → ℂ)} (hV : IsOpen V) (hN : volume N = 0)
    {f : (Fin e → ℂ) → ℝ} (hf : ContinuousOn f V) (h : ∀ y ∈ V, y ∉ N → 0 ≤ f y) :
    ∀ y ∈ V, 0 ≤ f y := by sorry
