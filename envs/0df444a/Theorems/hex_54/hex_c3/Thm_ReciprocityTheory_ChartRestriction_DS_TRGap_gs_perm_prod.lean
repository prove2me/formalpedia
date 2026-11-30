-- Prove2me | Theorems.hex_54.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_gs_perm_prod
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.gs_perm_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:33:37.035762+00:00
-- url     : https://prove2.me/theorems/54c3b8fe-0183-4f8b-a19c-b55ed93a734c
-- title:
--   TRGap: gs perm prod
-- statement:
--   The TRGap construction uses the gs perm prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/GsBasisPhys.lean#L18-L34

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.gs_perm_prod {l1 l2 : List (Fin n × Fin n)} (h : l1.Perm l2) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ (l1.map fun x => ExteriorAlgebra.ι ℂ (Pi.single x (1 : ℂ))).prod =
      σ • (l2.map fun x => ExteriorAlgebra.ι ℂ (Pi.single x (1 : ℂ))).prod := by sorry
