-- Prove2me | Theorems.hex_97.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adMat_unitary
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.adMat_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:15.053774+00:00
-- url     : https://prove2.me/theorems/97772964-36e4-5804-85a5-963a696cf332
-- title:
--   TRGap: ad Mat unitary
-- statement:
--   The TRGap construction uses the ad Mat unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L140-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdMatConjTranspose.lean#L140-L146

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.adMat_unitary {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) : (adMat ε k)ᴴ * adMat ε k = 1 := by sorry
