-- Prove2me | Theorems.hex_88.hex_1f.Thm_GlobalTheory_SmGL_RowOneCell_colRep_apply
-- name    : GlobalTheory.SmGL.RowOneCell.colRep_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:27:31.478496+00:00
-- url     : https://prove2.me/theorems/881f13a7-8dc4-5119-8cf4-7a077db09a5f
-- title:
--   Row One Cell: col Rep apply
-- statement:
--   The Row One Cell construction uses the col Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeJacquetRepEquivRow.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelativeJacquetRepEquivRow.lean#L15-L20

import Mathlib
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_37.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeJacquetRepEquivRow
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det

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

theorem GlobalTheory.SmGL.RowOneCell.colRep_apply (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (j : Bool) (g : Levi k fun i => Fin (sz u v i j))
    (w : ℂ ⊗[ℂ] ℂ) :
    colRep χ₁ χ₂ u v j g w =
      ((χ₁ (GeneralLinearGroup.det (g false)) * colChar v χ₂ j (GeneralLinearGroup.det (g true)) : ℂˣ) : ℂ) • w := by sorry
