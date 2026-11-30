-- Prove2me | Theorems.hex_d4.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDerivA_reproducing_smooth_compact_kernel
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA.reproducing_smooth_compact_kernel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:05:40.972739+00:00
-- url     : https://prove2.me/theorems/d435064a-2728-5275-a356-79758e58f32d
-- title:
--   Dec Deriv A: reproducing smooth compact kernel
-- statement:
--   The Dec Deriv A construction uses the reproducing smooth compact kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecDerivA.lean#L213-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecDerivA.lean#L213-L223

import Definitions.hex_68.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigLamLeOfKTypes
import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_c2.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_PsiFor
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_33.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDerivA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecDerivA.reproducing_smooth_compact_kernel (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (ν : Measure (S7.UJ ε)) [ν.IsHaarMeasure] :
    ∃ β : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      ∀ g ∈ UJset ε, ∀ v₁ v₂ : T.V, ⟪v₂, Ψ g v₁⟫_ℂ = ∫ y, β (S7.toM y) * ⟪v₂, Ψ (g * S7.toM y) v₁⟫_ℂ ∂ν := by sorry
