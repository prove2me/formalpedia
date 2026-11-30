-- Prove2me | Theorems.hex_da.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_le_nuJ
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.NE_le_nuJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:30:54.306593+00:00
-- url     : https://prove2.me/theorems/dad27281-48e7-551a-8612-d6063d15508a
-- title:
--   Dec Inf: NE le nu J
-- statement:
--   The Dec Inf construction uses the NE le nu J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SumFlatMapMap.lean#L108-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SumFlatMapMap.lean#L108-L141

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
import Definitions.hex_c0.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SumFlatMapMap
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.NE_le_nuJ {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hσ : IsURepOn (UJset ε) σ) (j : ℕ) :
    ∃ (Ws : List (List (Matrix (Fin n) (Fin n) ℂ))) (C : ℝ),
      (∀ w ∈ Ws, w.length ≤ j ∧ ∀ X ∈ w, inG ε X) ∧
      ∀ x : smD ε σ, NE (smE ε σ) j x ≤ C * nuJ σ Ws (x : H) := by sorry
