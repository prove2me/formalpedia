-- Prove2me | Theorems.hex_bc.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_isGlRep_tensVd
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TensK.isGlRep_tensVd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:39:04.756878+00:00
-- url     : https://prove2.me/theorems/bc9462b2-f6cd-5a00-b38e-235fd7ff8e73
-- title:
--   Tens K: is Gl Rep tens Vd
-- statement:
--   The Tens K construction uses the is Gl Rep tens Vd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L46-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/CasimirTensVd.lean#L46-L59

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS Finset
open ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TensK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TensK.isGlRep_tensVd (E : Fin n → Fin n → Module.End ℂ M) (hE : IsGlRep E) : IsGlRep (tensVd E) := by sorry
