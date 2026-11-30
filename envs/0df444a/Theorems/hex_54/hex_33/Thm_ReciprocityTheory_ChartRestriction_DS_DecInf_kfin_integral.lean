-- Prove2me | Theorems.hex_54.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_kfin_integral
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.kfin_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:00:22.212622+00:00
-- url     : https://prove2.me/theorems/5433ba0c-8a99-5b14-ab32-0040ac97e397
-- title:
--   Dec Inf: kfin integral
-- statement:
--   The Dec Inf construction uses the kfin integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SigLamSmoothOfGenSub.lean#L33-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SigLamSmoothOfGenSub.lean#L33-L81

import Definitions.hex_b8.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ContinuousDSWOrbit
import Definitions.hex_9b.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FinAlgSepKG
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_fd.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SigLamSmoothOfGenSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.kfin_integral (hσ : IsURepOn (UJset ε) σ) (u : H) {α : C(S7.KG ε, ℂ)} (hα : Mult1.Down.KF.Fin2 α) :
    Formalism.MainNotions.S.IsKFin ε σ (∫ k, α k • σ (S7.toMK k) u ∂(S7.muK ε)) := by sorry
