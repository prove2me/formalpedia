-- Prove2me | Theorems.hex_9a.hex_ad.Thm_GlobalTheory_SmGL_RowOneCell_piTensor_colRep_apply
-- name    : GlobalTheory.SmGL.RowOneCell.piTensor_colRep_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:27:22.727957+00:00
-- url     : https://prove2.me/theorems/9aad845c-93b5-5f19-a99b-049237cc1dbe
-- title:
--   Row One Cell: pi Tensor col Rep apply
-- statement:
--   The Row One Cell construction uses the pi Tensor col Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeJacquetRepEquivRow.lean#L25-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeJacquetRepEquivRow.lean#L25-L34

import Mathlib
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_37.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeJacquetRepEquivRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.RowOneCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.RowOneCell.piTensor_colRep_apply (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (x : ∀ j, Levi k fun i => Fin (sz u v i j))
    (y : ⨂[ℂ] _ : Bool, ℂ ⊗[ℂ] ℂ) :
    piTensor (colRep χ₁ χ₂ u v) x y = (cellScal χ₁ χ₂ u v x : ℂ) • y := by sorry
