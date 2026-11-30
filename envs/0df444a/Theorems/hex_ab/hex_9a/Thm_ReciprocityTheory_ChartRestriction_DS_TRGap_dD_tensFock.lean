-- Prove2me | Theorems.hex_ab.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dD_tensFock
-- name    : ReciprocityTheory.ChartRestriction.DS.TRGap.dD_tensFock
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:47:24.40937+00:00
-- url     : https://prove2.me/theorems/ab9abd79-6513-5b14-b251-d46fab930801
-- title:
--   TRGap: d D tens Fock
-- statement:
--   The TRGap construction uses the d D tens Fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LayerLeGeneratedTensorFock.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/LayerLeGeneratedTensorFock.lean#L33-L40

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

theorem ReciprocityTheory.ChartRestriction.DS.TRGap.dD_tensFock {E : Fin n → Fin n → Module.End ℂ N} {S : Submodule ℂ N}
    (hS : ∀ a b, ∀ v ∈ S, E a b v ∈ S) {y : TensorProduct ℂ N (Fock n)} (hy : y ∈ tensFock (n := n) S) :
    (dOp ε (eT E) cpT + dOp' ε (eT E) cmT) y ∈ tensFock S := by sorry
