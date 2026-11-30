-- Prove2me | Theorems.hex_ad.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_QuotA_image_le_closGen
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.image_le_closGen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:30:28.629944+00:00
-- url     : https://prove2.me/theorems/ade74c6b-53fa-5a31-bf69-f3ac33cfec9b
-- title:
--   Quot A: image le clos Gen
-- statement:
--   The Quot A construction uses the image le clos Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ImageLeClosGen.lean#L105-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/ImageLeClosGen.lean#L105-L151

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_e2.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_ImageLeClosGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.QuotA
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.QuotA.image_le_closGen {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (A : Fin n → Fin n → Module.End ℂ Y)
    (G X : Submodule ℂ Y) (lam' : Fin n → ℝ) (φ : Y →ₗ[ℂ] smD ε (rreg ε))
    (hφ : ∀ a b, ∀ y ∈ G, φ (A a b y) = smE ε (rreg ε) a b (φ y))
    (hK3 : ∀ ψ : Y →ₗ[ℂ] smD ε (rreg ε), (∀ a b, ∀ y ∈ G, ψ (A a b y) = smE ε (rreg ε) a b (ψ y)) →
      ∀ x ∈ X, ψ x ≠ 0 → ∃ W : Submodule ℂ (smD ε (rreg ε)), W ≤ X.map ψ ∧
        IsKIrrHW ε (smE ε (rreg ε)) (lowK ε lam') W ∧
        ∀ v ∈ W, casimir (smE ε (rreg ε)) v = (casVal lam' : ℂ) • v)
    (ys : Y) (hline : ∀ ψ : Y →ₗ[ℂ] smD ε (rreg ε), (∀ a b, ∀ y ∈ G, ψ (A a b y) = smE ε (rreg ε) a b (ψ y)) →
      ∀ w ∈ X.map ψ, IsKHWVec ε (smE ε (rreg ε)) (lowK ε lam') w → ∃ c : ℂ, w = c • ψ ys)
    (W : Submodule ℂ (smD ε (rreg ε))) (hW : IsKIrrHW ε (smE ε (rreg ε)) (lowK ε lam') W)
    (hcas : ∀ v ∈ W, casimir (smE ε (rreg ε)) v = (casVal lam' : ℂ) • v) (hys : φ ys ∈ W) :
    ∀ x' ∈ X, ((φ x' : smD ε (rreg ε)) : L2 ε) ∈ closGen (smE ε (rreg ε)) W := by sorry
