-- Prove2me | Theorems.hex_94.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_inG_of_entry
-- name    : ReciprocityTheory.ChartRestriction.DS.SmDerA.inG_of_entry
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:18:41.143372+00:00
-- url     : https://prove2.me/theorems/94d81ba1-e689-5cc6-9325-1829dab2282c
-- title:
--   Sm Der A: in G of entry
-- statement:
--   The Sm Der A construction uses the in G of entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L374-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L374-L381

import Definitions.hex_dd.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDS
import Definitions.hex_67.hex_2c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothBr
import Definitions.hex_cd.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.SmDerA
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.SmDerA.inG_of_entry {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, star (X j i) * (if ε j then 1 else -1) + (if ε i then 1 else -1) * X i j = 0) :
    inG ε X := by sorry
