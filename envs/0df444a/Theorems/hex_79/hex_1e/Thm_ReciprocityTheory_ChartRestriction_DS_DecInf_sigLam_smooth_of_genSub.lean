-- Prove2me | Theorems.hex_79.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_sigLam_smooth_of_genSub
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.sigLam_smooth_of_genSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:00:14.212403+00:00
-- url     : https://prove2.me/theorems/791e65d9-ad78-5f67-92fc-173e1df927bb
-- title:
--   Dec Inf: sig Lam smooth of gen Sub
-- statement:
--   The Dec Inf construction uses the sig Lam smooth of gen Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SigLamSmoothOfGenSub.lean#L108-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SigLamSmoothOfGenSub.lean#L108-L112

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
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.sigLam_smooth_of_genSub {y : smD ε (rreg ε)}
    (hyH : ((y : smD ε (rreg ε)) : L2 ε) ∈ Hlam ε Ψ v₀) :
    IsSmoothVecU ε (sigLam ε Ψ v₀) (⟨(y : L2 ε), hyH⟩ : Hlam ε Ψ v₀) := by sorry
