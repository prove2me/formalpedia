-- Prove2me | Theorems.hex_99.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_permIns_succ
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.permIns_succ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T04:38:24.913375+00:00
-- url     : https://prove2.me/theorems/992b0474-a0d7-4c15-9a2d-2185a535308e
-- title:
--   Capelli: perm Ins succ
-- statement:
--   The Capelli construction uses the perm Ins succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/CapelliIdentity/BasicCycleRangeLastCastSucc.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/CapelliIdentity/BasicCycleRangeLastCastSucc.lean#L17-L19

import Definitions.hex_f7.hex_a9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_CapelliCentralStatement
import Definitions.hex_df.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_BasicCycleRangeLastCastSucc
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.permIns_succ {p : ℕ} (i : Fin (p + 1)) (τ : Equiv.Perm (Fin p)) (j : Fin p) :
    permIns i τ j.succ = i.succAbove (τ j) := by sorry
