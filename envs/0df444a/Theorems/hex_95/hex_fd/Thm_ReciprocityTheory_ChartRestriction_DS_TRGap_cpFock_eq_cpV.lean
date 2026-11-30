-- Prove2me | Theorems.hex_95.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cpFock_eq_cpV
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.cpFock_eq_cpV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:43:15.225024+00:00
-- url     : https://prove2.me/theorems/95fd7f4b-ffb2-55b0-90b2-386fe444b136
-- title:
--   TRGap: cp Fock eq cp V
-- statement:
--   The TRGap construction uses the cp Fock eq cp V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L93-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L93-L93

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.cpFock_eq_cpV (i a : Fin n) : cpFock i a = cpV (Pi.single (i, a) (1 : ℂ)) := by sorry
