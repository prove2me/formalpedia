-- Prove2me | Theorems.hex_7b.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dualV_single
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.dualV_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:43:13.638428+00:00
-- url     : https://prove2.me/theorems/7b26801f-a58a-5657-a8d1-9895c70dd965
-- title:
--   TRGap: dual V single
-- statement:
--   The TRGap construction uses the dual V single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L95-L98

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.dualV_single (x : Fin n × Fin n) :
    dualV (Pi.single x (1 : ℂ)) = LinearMap.proj (R := ℂ) (φ := fun _ : Fin n × Fin n => ℂ) x := by sorry
