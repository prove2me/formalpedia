-- Prove2me | Theorems.hex_b2.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_sVec_deg
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.sVec_deg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:29:22.806647+00:00
-- url     : https://prove2.me/theorems/b2c75fe5-e0fa-5832-bd3c-884b087f80fb
-- title:
--   TRGap: s Vec deg
-- statement:
--   The TRGap construction uses the s Vec deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L94-L99

import Definitions.hex_44.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_FockWeights
import Definitions.hex_07.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_GsBasisPhys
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.sVec_deg (ε : Fin n → Bool) : sVec ε ∈ ⋀[ℂ]^(sDeg ε) (Fin n × Fin n → ℂ) := by sorry
