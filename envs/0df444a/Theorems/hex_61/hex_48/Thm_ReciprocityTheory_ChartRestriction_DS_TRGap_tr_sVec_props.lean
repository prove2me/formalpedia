-- Prove2me | Theorems.hex_61.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_tr_sVec_props
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.tr_sVec_props
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:29:20.862111+00:00
-- url     : https://prove2.me/theorems/61487fbc-5889-5165-a4c8-98255b89c080
-- title:
--   TRGap: tr s Vec props
-- statement:
--   The TRGap construction uses the tr s Vec props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L83-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L83-L92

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.tr_sVec_props (ε : Fin n → Bool) :
    sVec ε ∈ physFock ε ∧ sVec ε ≠ 0 ∧
      (∀ a, sgE ε cpFock cmFock a a (sVec ε) = (((rhoHol ε - rhoN ε) a : ℝ) : ℂ) • sVec ε) ∧
      ∀ a b, b < a → ε a = ε b → sgE ε cpFock cmFock a b (sVec ε) = 0 := by sorry
