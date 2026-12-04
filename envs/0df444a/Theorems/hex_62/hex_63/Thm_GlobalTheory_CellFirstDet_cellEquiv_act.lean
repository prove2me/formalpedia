-- Prove2me | Theorems.hex_62.hex_63.Thm_GlobalTheory_CellFirstDet_cellEquiv_act
-- name    : GlobalTheory.CellFirstDet.cellEquiv_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:39:11.261854+00:00
-- url     : https://prove2.me/theorems/626321ed-a10c-5fdc-a26c-3c715afaa75e
-- title:
--   Cell First Det: cell Equiv act
-- statement:
--   The Cell First Det construction uses the cell Equiv act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCellFunctorEquiv.lean#L326-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCellFunctorEquiv.lean#L326-L335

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

theorem GlobalTheory.CellFirstDet.cellEquiv_act (hχ₁ : IsSmoothChar χ₁) (F : CellSp χ₁ χ₂ u v) (g : GL (Fin 1) k × GL (Fin (u + v)) k) :
    cellEquiv χ₁ χ₂ u v hχ₁ (cellFunctor (what₂ u v) (cols u v) (detPair χ₁ χ₂ u v) (leviTwo k (Fin 1) (Fin (u + v)) g) F) =
      ((χ₁ * absPow k (-(u : ℂ) / 2)) (GeneralLinearGroup.det g.1) : ℂ) •
        prod₂ (detRep (Fin u) (χ₁ * absPow k (1 / 2))) (detRep (Fin v) χ₂) g.2 (cellEquiv χ₁ χ₂ u v hχ₁ F) := by sorry
