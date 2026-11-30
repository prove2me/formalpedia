-- Prove2me | Theorems.hex_d1.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_cas_pair
-- name    : ReciprocityTheory.ChartRestriction.DS.SmDerA.cas_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T14:18:41.138674+00:00
-- url     : https://prove2.me/theorems/d1254286-4a3c-52ee-b446-71e59a60e0ab
-- title:
--   Sm Der A: cas pair
-- statement:
--   The Sm Der A construction uses the cas pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L436-L450
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothA.lean#L436-L450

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
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (E : Fin n → Fin n → Module.End ℂ M)

theorem ReciprocityTheory.ChartRestriction.DS.SmDerA.cas_pair (ε : Fin n → Bool) (p : Fin n × Fin n) :
    -((casWt p * casSg ε p) • (actM E (casGen ε p) * actM E (casGen ε p))) +
      -((casWt p.swap * casSg ε p.swap) • (actM E (casGen ε p.swap) * actM E (casGen ε p.swap))) =
      E p.1 p.2 * E p.2 p.1 + E p.2 p.1 * E p.1 p.2 := by sorry
