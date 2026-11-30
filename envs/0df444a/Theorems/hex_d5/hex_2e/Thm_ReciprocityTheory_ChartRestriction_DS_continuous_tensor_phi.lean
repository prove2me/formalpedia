-- Prove2me | Theorems.hex_d5.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_continuous_tensor_phi
-- name    : ReciprocityTheory.ChartRestriction.DS.continuous_tensor_phi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:34:21.031031+00:00
-- url     : https://prove2.me/theorems/d52ed8c5-e6d7-54a8-a01d-3efb8d45e4a0
-- title:
--   DS: continuous tensor phi
-- statement:
--   The DS construction uses the continuous tensor phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/ContinuousUnitaryMatrix.lean#L145-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/ContinuousUnitaryMatrix.lean#L145-L157

import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_c4.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ContinuousUnitaryMatrix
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
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}

theorem ReciprocityTheory.ChartRestriction.DS.continuous_tensor_phi (dual : Bool) (c d : Fin n) :
    Continuous (fun g : Formalism.REAL.UJ ε => oa1Phi dual (Formalism.MainNotions.S.umat g) c d) := by sorry
