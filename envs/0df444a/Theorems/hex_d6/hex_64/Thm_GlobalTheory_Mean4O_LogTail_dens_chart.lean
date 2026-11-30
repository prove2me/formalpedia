-- Prove2me | Theorems.hex_d6.hex_64.Thm_GlobalTheory_Mean4O_LogTail_dens_chart
-- name    : GlobalTheory.Mean4O.LogTail.dens_chart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:49:29.263525+00:00
-- url     : https://prove2.me/theorems/d664ccee-122e-5610-b3f1-33feb836ee09
-- title:
--   Log Tail: dens chart
-- statement:
--   The Log Tail construction uses the dens chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralTailBoundExists.lean#L89-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralTailBoundExists.lean#L89-L125

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
import Definitions.hex_cf.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistributionStatement
import Definitions.hex_4d.hex_c2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntA
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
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
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.LogTail
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.Mean4O.LogTail.dens_chart {A : FinHolAtlas e X} {Z : Set X} (hZ : IsClosed Z) {Φ : Fin e → LocPot X}
    (hΦ : ∀ i, PotOff A Z (Φ i)) (j k : Fin A.n) (y : Fin e → ℂ) (hy : y ∈ (A.chart j).target)
    (hyk : (A.chart j).symm y ∈ (A.chart k).source) (hyZ : (A.chart j).symm y ∉ Z) :
    locDens A Φ j y = locDens A Φ k (A.chart k ((A.chart j).symm y)) *
        ‖LinearMap.det (fderiv ℂ (A.chart k ∘ (A.chart j).symm) y :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ^ 2 := by sorry
