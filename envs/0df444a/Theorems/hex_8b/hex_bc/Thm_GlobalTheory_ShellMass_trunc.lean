-- Prove2me | Theorems.hex_8b.hex_bc.Thm_GlobalTheory_ShellMass_trunc
-- name    : GlobalTheory.ShellMass.trunc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:19:34.682055+00:00
-- url     : https://prove2.me/theorems/8bbcf1ef-4285-59dc-814c-487748244504
-- title:
--   Shell Mass: trunc
-- statement:
--   The Shell Mass construction uses the trunc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L197-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L197-L233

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

theorem GlobalTheory.ShellMass.trunc [CompactSpace X] [T2Space X] {Om : LocPot X} {Z : Set X} {u : X → ℝ} {M : ℝ} (hM : 2 ≤ M)
    (hZ : IsClosed Z) (hZ0 : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Z) = 0)
    (hO : IsPotential A Om) (hOp : IsPsh A Om) (hu : A.SmoothOn Zᶜ u) (hu0 : ∀ x, x ∉ Z → u x ≤ 0)
    (hp : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z → ∀ w,
      0 ≤ leviAt A Om j y w + levi (u ∘ (A.chart j).symm) y w)
    (hc : A.Smooth u ∨ ToBot Z u) :
    ∃ (v : X → ℝ) (η : ℝ), A.Smooth v ∧ IsPsh A (Om + LocPot.ofFun v) ∧ (∀ x, -M ≤ v x ∧ v x ≤ 0) ∧
      0 ≤ η ∧ η ≤ 1 / 4 ∧ (∀ x, x ∉ Z → -M + 2 ≤ u x → v x = u x - η) ∧ ∀ x, x ∉ Z → u x - η ≤ v x := by sorry
