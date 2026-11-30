-- Prove2me | Theorems.hex_6e.hex_a5.Thm_GlobalTheory_Mean4O_CombInt_integrable_tail
-- name    : GlobalTheory.Mean4O.CombInt.integrable_tail
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:09.597215+00:00
-- url     : https://prove2.me/theorems/6ea57a3b-918a-580f-ac8d-af5812c82134
-- title:
--   Comb Int: integrable tail
-- statement:
--   The Comb Int construction uses the integrable tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralContinuityEstimate.lean#L119-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralContinuityEstimate.lean#L119-L133

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_82.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimate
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
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombInt
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {Z : Set X} {r : X → ℝ} {Om : LocPot X}

theorem GlobalTheory.Mean4O.CombInt.integrable_tail [CompactSpace X] [T2Space X] (hb : IsBd A Z r Om) (Q : ChartPartition A)
    {T : Fin e → LocPot X} (hT : MIntegrable A T (cut Z Set.univ fun x => Real.log (r x))) (R : ℝ) (j : Fin A.n) :
    IntegrableOn (fun y => Q.χ j ((A.chart j).symm y) *
      cut Z {x | R ≤ r x} (fun x => Real.log (r x)) ((A.chart j).symm y) * locDens A T j y) (A.chart j).target := by sorry
