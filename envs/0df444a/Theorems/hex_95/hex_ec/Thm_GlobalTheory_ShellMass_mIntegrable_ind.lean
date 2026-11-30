-- Prove2me | Theorems.hex_95.hex_ec.Thm_GlobalTheory_ShellMass_mIntegrable_ind
-- name    : GlobalTheory.ShellMass.mIntegrable_ind
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:53:07.81734+00:00
-- url     : https://prove2.me/theorems/95ece0eb-4605-58ca-8e61-336885a0154c
-- title:
--   Shell Mass: m Integrable ind
-- statement:
--   The Shell Mass construction uses the m Integrable ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L504-L545
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L504-L545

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
variable [MeasurableSpace X] [BorelSpace X]
variable [CompactSpace X] [T2Space X]

theorem GlobalTheory.ShellMass.mIntegrable_ind {Φ : Fin e → LocPot X} {U : Set X} (hU : IsOpen U)
    (hc : ∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    (h0 : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ U → 0 ≤ locDens A Φ j y)
    (O : ℕ → Set X) (hO : ∀ n, IsOpen (O n)) (hm : Monotone O) (hU' : ⋃ n, O n = U)
    (Ψ : ℕ → Fin e → LocPot X) (hΨ : ∀ n i, IsPotential A (Ψ n i)) (hp : ∀ n i, IsPsh A (Ψ n i))
    (hle : ∀ n j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ O n →
      locDens A Φ j y ≤ locDens A (Ψ n) j y) {C : ℝ} (hC : ∀ n, mInt A (Ψ n) (fun _ => 1) ≤ C) :
    MIntegrable A Φ (U.indicator fun _ => 1) := by sorry
