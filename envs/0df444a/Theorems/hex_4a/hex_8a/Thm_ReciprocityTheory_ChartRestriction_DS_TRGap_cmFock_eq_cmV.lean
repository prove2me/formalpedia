-- Prove2me | Theorems.hex_4a.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cmFock_eq_cmV
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.cmFock_eq_cmV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:43:17.429128+00:00
-- url     : https://prove2.me/theorems/4a8ae678-4f54-5782-8ba1-eb0dbebd0263
-- title:
--   TRGap: cm Fock eq cm V
-- statement:
--   The TRGap construction uses the cm Fock eq cm V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L100-L102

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.cmFock_eq_cmV (i a : Fin n) : cmFock i a = cmV (Pi.single (i, a) (1 : ℂ)) := by sorry
