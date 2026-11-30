-- Prove2me | Theorems.hex_d5.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_isPolyN_cminor
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.isPolyN_cminor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:40:50.21738+00:00
-- url     : https://prove2.me/theorems/d5dcb599-9544-5aef-b8ca-70288fdb29f7
-- title:
--   Lem K: is Poly N cminor
-- statement:
--   The Lem K construction uses the is Poly N cminor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L152-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L152-L166

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.isPolyN_cminor {p : ℕ} (E : Fin n → Fin n → R) (Rw Cl : Fin p → Fin n) (s : ℂ) :
    IsPolyN (fun x => Capelli.cminor E Rw Cl (x - s)) (p + 1) := by sorry
