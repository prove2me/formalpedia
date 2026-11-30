-- Prove2me | Theorems.hex_89.hex_93.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_capEntry_sub
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.capEntry_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:39:24.660234+00:00
-- url     : https://prove2.me/theorems/8993042e-2179-5159-a5eb-afb40f9e292e
-- title:
--   Lem K: cap Entry sub
-- statement:
--   The Lem K construction uses the cap Entry sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L143-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEeVOfCapelli.lean#L143-L150

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.capEntry_sub (E : Fin n → Fin n → R) (x t : ℂ) (a b : Fin n) :
    Capelli.capEntry E (x - t) a b =
      (E a b - if a = b then algebraMap ℂ R t else 0) + x • (if a = b then (1 : R) else 0) := by sorry
