-- Prove2me | Theorems.hex_8f.hex_c8.Thm_GlobalTheory_LogRInt_logR_integrable_of_resolution
-- name    : GlobalTheory.LogRInt.logR_integrable_of_resolution
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:01:52.527018+00:00
-- url     : https://prove2.me/theorems/8fc87112-7cfb-5a4c-bcf2-5f216f98888a
-- title:
--   Log RInt: log R integrable of resolution
-- statement:
--   The Log RInt construction uses the log R integrable of resolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularIntegralBoundaryPotential.lean#L154-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularIntegralBoundaryPotential.lean#L154-L194

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Definitions.hex_d5.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LogResolutionProjectiveLine_09840aae280abe50
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPshExhaustionWeights
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpere
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereExhaustionLimit
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_5b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularIntegralBoundaryPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open ReciprocityTheory.AnForm.P GlobalTheory.Mean4O GlobalTheory.LogResCurv
open scoped ENNReal
open GlobalTheory GlobalTheory.LogRInt

theorem GlobalTheory.LogRInt.logR_integrable_of_resolution (hR : GlobalTheory.Published.AnalyticLogResolution)
    (d : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas d X)
    (hproj : IsProjective A) (m : ℕ) (α : LocPot X) (Λ : Fin m → LocPot X) (σ : Fin m → X → X → ℂ) (c : ℝ)
    (hset : IsBoundarySetting A α Λ σ c) (Z : Set X) (n : ℕ) (hZ : IsIrreducibleAnalytic A Z)
    (hreg : (regularLocus A Z n).Nonempty) (hZbd : ¬ Z ⊆ boundary σ) :
    regIntegral A Z n (poincarePot α Λ σ c) (regularLocus A Z n \ boundary σ)
      (fun y => ENNReal.ofReal (1 + ∑ i, Real.log (GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.rFun (Λ i) (σ i) y))) < ⊤ := by sorry
