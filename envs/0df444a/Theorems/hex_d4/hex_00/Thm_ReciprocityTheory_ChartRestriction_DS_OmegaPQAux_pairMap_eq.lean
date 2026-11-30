-- Prove2me | Theorems.hex_d4.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_OmegaPQAux_pairMap_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.pairMap_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:03:32.07435+00:00
-- url     : https://prove2.me/theorems/d400050d-aa9b-5bdf-9833-2dbd43648a3b
-- title:
--   Omega PQAux: pair Map eq
-- statement:
--   The Omega PQAux construction uses the pair Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L218-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaPQA.lean#L218-L233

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

theorem ReciprocityTheory.ChartRestriction.DS.OmegaPQAux.pairMap_eq (ε : Fin n → Bool) : pairMap ε = Amap ε ∘ Gl ε ∘ Fmap ε := by sorry
