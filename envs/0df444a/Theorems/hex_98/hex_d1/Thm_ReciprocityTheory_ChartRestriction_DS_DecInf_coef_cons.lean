-- Prove2me | Theorems.hex_98.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_coef_cons
-- name    : ReciprocityTheory.ChartRestriction.DS.DecInf.coef_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:30:50.598761+00:00
-- url     : https://prove2.me/theorems/98d1e41a-9254-5fa7-a25f-0a44b2729299
-- title:
--   Dec Inf: coef cons
-- statement:
--   The Dec Inf construction uses the coef cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SumFlatMapMap.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/InfinitesimalDecay/SumFlatMapMap.lean#L54-L57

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

theorem ReciprocityTheory.ChartRestriction.DS.DecInf.coef_cons (p : Fin n × Fin n) (w : List (Fin n × Fin n)) (b : Bool) (s : Fin w.length → Bool) :
    coefOf (p :: w) (Fin.cons b s : Fin (w.length + 1) → Bool) = (if b then Complex.I else 1) * coefOf w s := by sorry
