-- Prove2me | Theorems.hex_a3.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_mp_Fmap
-- name    : ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.mp_Fmap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:05:50.369104+00:00
-- url     : https://prove2.me/theorems/a348af6d-6722-4b9e-9859-c0d0482c45e9
-- title:
--   Omega PQAux: mp Fmap
-- statement:
--   The Omega PQAux construction uses the mp Fmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L105-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L105-L156

import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_81.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.OmegaPQAux
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.mp_Fmap (ε : Fin n → Bool) : MeasurePreserving (Fmap ε) volume volume := by sorry
