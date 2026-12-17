-- Prove2me | Theorems.hex_49.hex_b2.Thm_GlobalTheory_Mean4O_HessComb_cHess_sum
-- name    : GlobalTheory.Mean4O.HessComb.cHess_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:24:42.246481+00:00
-- url     : https://prove2.me/theorems/49b21c62-5163-539b-87d6-8390fd2132d0
-- title:
--   Hess Comb: c Hess sum
-- statement:
--   The Hess Comb construction uses the c Hess sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HessianRelationLinearCombination.lean#L26-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HessianRelationLinearCombination.lean#L26-L43

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfWeightLocPot
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjective
import Definitions.hex_38.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianOfCombinationMetricLinearStatement
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DownwardChartLocalHolomorphicSectionStatement
import Definitions.hex_07.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHessianZeroOfLeviZeroStatement
import Definitions.hex_59.hex_c2.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpaCHessComp
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_61.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_DetUpdateColEq
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationLinearCombination
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ContDiff
open ReciprocityTheory.L2DbarEstimates (cHess)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.HessComb

theorem GlobalTheory.Mean4O.HessComb.cHess_sum {n : ℕ} {ι : Type} (s : Finset ι) {Ω : Set (ReciprocityTheory.L2DbarEstimates.V n)} (hΩ : IsOpen Ω) (q : ι → ReciprocityTheory.L2DbarEstimates.V n → ℝ)
    (hq : ∀ l, ContDiffOn ℝ ∞ (q l) Ω) (t : ι → ℝ) (g : ReciprocityTheory.L2DbarEstimates.V n → ℝ) (hg : ContDiffOn ℝ ∞ g Ω) {y : ReciprocityTheory.L2DbarEstimates.V n} (hy : y ∈ Ω) :
    cHess n (fun w => ((g w + ∑ l ∈ s, t l * q l w : ℝ) : ℂ)) y =
      cHess n (fun w => (g w : ℂ)) y + ∑ l ∈ s, (t l : ℂ) • cHess n (fun w => (q l w : ℂ)) y := by sorry
