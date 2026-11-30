-- Prove2me | Theorems.hex_5c.hex_51.Thm_GlobalTheory_ShellMass_chart_le_mass
-- name    : GlobalTheory.ShellMass.chart_le_mass
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:52:55.985387+00:00
-- url     : https://prove2.me/theorems/5c51ca51-7d3a-5bc4-a602-0ba8b3188d88
-- title:
--   Shell Mass: chart le mass
-- statement:
--   The Shell Mass construction uses the chart le mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L469-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralCutoffLogDecay.lean#L469-L502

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

theorem GlobalTheory.ShellMass.chart_le_mass (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (hp : ∀ i, IsPsh A (Φ i))
    (j : Fin A.n) {S : Set (Fin e → ℂ)} (hS : S ⊆ (A.chart j).target) (hSc : IsCompact S) :
    ∫⁻ y in S, ENNReal.ofReal (locDens A Φ j y) ≤ ENNReal.ofReal (mInt A Φ fun _ => 1) := by sorry
