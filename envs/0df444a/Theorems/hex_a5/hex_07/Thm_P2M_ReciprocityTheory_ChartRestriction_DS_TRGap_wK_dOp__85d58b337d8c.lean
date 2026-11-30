-- Prove2me | Theorems.hex_a5.hex_07.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_dOp__85d58b337d8c
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_dOp__85d58b337d8c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:19.052212+00:00
-- url     : https://prove2.me/theorems/a5070cc6-077a-5465-ac61-0322fe1ab772
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS TRGap w K d Op  85d58b337d8c: P2 M Reciprocity Theory Chart Restriction DS TRGap w K d Op  85d58b337d8c
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS TRGap w K d Op  85d58b337d8c construction uses the P2 M Reciprocity Theory Chart Restriction DS TRGap w K d Op  85d58b337d8c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L226-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TraceGap/AdPhysApplySingle.lean#L226-L261

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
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
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_dOp__85d58b337d8c (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {k : Matrix (Fin n) (Fin n) ℂ}
    (hk : k ∈ Kset ε) :
    wK hD hk * dOp' ε (eT E) cmT = dOp' ε (eT E) cmT * wK hD hk := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«TRGap».«wK_dOp'» := P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_wK_dOp__85d58b337d8c
