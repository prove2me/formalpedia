-- Prove2me | Theorems.hex_aa.hex_1f.Thm_GlobalTheory_CellFirstDet_cellEquiv_val
-- name    : GlobalTheory.CellFirstDet.cellEquiv_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:39:10.887425+00:00
-- url     : https://prove2.me/theorems/aa1f7b71-f4ef-5849-800a-ef68a13feb53
-- title:
--   Cell First Det: cell Equiv val
-- statement:
--   The Cell First Det construction uses the cell Equiv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCellFunctorEquiv.lean#L317-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCellFunctorEquiv.lean#L317-L318

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellFirstDet
open DetProdCells
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ)

theorem GlobalTheory.CellFirstDet.cellEquiv_val (hχ₁ : IsSmoothChar χ₁) (F : CellSp χ₁ χ₂ u v) (y : GL (Fin (u + v)) k) :
    (cellEquiv χ₁ χ₂ u v hχ₁ F).1.1 y = theta χ₁ χ₂ u v (F.1.1 (leviTwo k (Fin 1) (Fin (u + v)) (1, y))) := by sorry
