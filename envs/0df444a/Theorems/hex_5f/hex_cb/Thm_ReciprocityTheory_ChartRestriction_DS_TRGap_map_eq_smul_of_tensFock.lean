-- Prove2me | Theorems.hex_5f.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_map_eq_smul_of_tensFock
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.map_eq_smul_of_tensFock
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:47:31.726933+00:00
-- url     : https://prove2.me/theorems/5fcb0ab8-2f56-5555-a795-ee6111d26112
-- title:
--   TRGap: map eq smul of tens Fock
-- statement:
--   The TRGap construction uses the map eq smul of tens Fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LayerLeGeneratedTensorFock.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LayerLeGeneratedTensorFock.lean#L75-L84

import Definitions.hex_88.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_TensFockInfPhysSub
import Definitions.hex_7e.hex_53.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ProjectionCommutesDerivedAction
import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_eb.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_LayerLeGeneratedTensorFock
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
variable {N : Type*} [AddCommGroup N] [Module ℂ N]
variable {E : Fin n → Fin n → Module.End ℂ N} {V : Submodule ℂ N}

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.map_eq_smul_of_tensFock {S : Submodule ℂ N} {F : Module.End ℂ N} {c : ℂ} (hF : ∀ v ∈ S, F v = c • v)
    {y : TensorProduct ℂ N (Fock n)} (hy : y ∈ tensFock (n := n) S) :
    TensorProduct.map F LinearMap.id y = c • y := by sorry
