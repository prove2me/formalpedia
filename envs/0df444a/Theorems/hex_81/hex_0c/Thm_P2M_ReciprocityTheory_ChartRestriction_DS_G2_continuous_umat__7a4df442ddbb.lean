-- Prove2me | Theorems.hex_81.hex_0c.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_G2_continuous_umat__7a4df442ddbb
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_G2_continuous_umat__7a4df442ddbb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:51:09.363803+00:00
-- url     : https://prove2.me/theorems/810c2fd6-909f-5af9-b301-b80d1aa9796e
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS G2 continuous umat  7a4df442ddbb: P2 M Reciprocity Theory Chart Restriction DS G2 continuous umat  7a4df442ddbb
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS G2 continuous umat  7a4df442ddbb construction uses the P2 M Reciprocity Theory Chart Restriction DS G2 continuous umat  7a4df442ddbb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ContinuousUnitaryMatrix.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/ExceptionalGroupG2/TensorProductsG2/ContinuousUnitaryMatrix.lean#L140-L141

import Definitions.hex_0d.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_HasDerivAtInvExpCurveEntry
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_a9.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_ContinuousUnitaryMatrix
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_G2_continuous_umat__7a4df442ddbb : Continuous (fun g : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat g) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«G2».«continuous_umat'» := P2M_ReciprocityTheory_ChartRestriction_DS_G2_continuous_umat__7a4df442ddbb
