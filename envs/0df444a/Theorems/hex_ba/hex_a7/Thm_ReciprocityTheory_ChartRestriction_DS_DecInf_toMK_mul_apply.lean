-- Prove2me | Theorems.hex_ba.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_toMK_mul_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.toMK_mul_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:00:13.949323+00:00
-- url     : https://prove2.me/theorems/baa7df43-28da-54e1-aca1-26414525f59e
-- title:
--   Dec Inf: to MK mul apply
-- statement:
--   The Dec Inf construction uses the to MK mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SigLamSmoothOfGenSub.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SigLamSmoothOfGenSub.lean#L27-L31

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

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.toMK_mul_apply (hσ : IsURepOn (UJset ε) σ) (k₀ k : S7.KG ε) (u : H) :
    σ (S7.toMK (k₀ * k)) u = σ (S7.toMK k₀) (σ (S7.toMK k) u) := by sorry
