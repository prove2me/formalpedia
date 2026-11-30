-- Prove2me | Theorems.hex_ae.hex_d6.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_continuous_umat__94dcebdcc903
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_continuous_umat__94dcebdcc903
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:34:17.653289+00:00
-- url     : https://prove2.me/theorems/aed6e8ba-1b55-5bf4-8190-6b2872130bd4
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS continuous umat  94dcebdcc903: P2 M Reciprocity Theory Chart Restriction DS continuous umat  94dcebdcc903
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS continuous umat  94dcebdcc903 construction uses the P2 M Reciprocity Theory Chart Restriction DS continuous umat  94dcebdcc903 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/ContinuousUnitaryMatrix.lean#L140-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/ContinuousUnitaryMatrix.lean#L140-L140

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_continuous_umat__94dcebdcc903 : Continuous (fun g : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat g) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«continuous_umat'» := P2M_ReciprocityTheory_ChartRestriction_DS_continuous_umat__94dcebdcc903
