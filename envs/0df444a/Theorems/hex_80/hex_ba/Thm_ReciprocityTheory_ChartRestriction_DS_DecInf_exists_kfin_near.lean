-- Prove2me | Theorems.hex_80.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_exists_kfin_near
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.exists_kfin_near
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:02:15.228866+00:00
-- url     : https://prove2.me/theorems/80ba1b69-9223-5fc2-ac1d-0c2be263f9b6
-- title:
--   Dec Inf: exists kfin near
-- statement:
--   The Dec Inf construction uses the exists kfin near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/KernelCondition.lean#L14-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/KernelCondition.lean#L14-L60

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_fd.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SigLamSmoothOfGenSub
import Definitions.hex_68.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KFiniteVectorsInGeneratedSubmodule
import Definitions.hex_64.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_KernelCondition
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.exists_kfin_near {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
    (hlam : S7.IsHCParam lam) (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0)
    (Ws : List (List (Matrix (Fin n) (Fin n) ℂ))) (hWs : ∀ w ∈ Ws, ∀ X ∈ w, inG ε X)
    (u : Hlam ε Ψ v₀) (hu : IsSmoothVecU ε (sigLam ε Ψ v₀) u) {e : ℝ} (he : 0 < e) :
    ∃ x : Hlam ε Ψ v₀, Formalism.MainNotions.S.IsKFin ε (sigLam ε Ψ v₀) x ∧ nuJ (sigLam ε Ψ v₀) Ws (u - x) < e := by sorry
