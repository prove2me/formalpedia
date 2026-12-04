-- Prove2me | Theorems.hex_d1.hex_24.Thm_P2M_GlobalTheory_CellFirstDet_prod__val_6416faa5877d
-- name    : P2M_GlobalTheory_CellFirstDet_prod__val_6416faa5877d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:52:04.823494+00:00
-- url     : https://prove2.me/theorems/d124a911-6edb-521e-ad5f-9cd177497b55
-- title:
--   P2 M Global Theory Cell First Det prod  val 6416faa5877d: P2 M Global Theory Cell First Det prod  val 6416faa5877d
-- statement:
--   The P2 M Global Theory Cell First Det prod  val 6416faa5877d construction uses the P2 M Global Theory Cell First Det prod  val 6416faa5877d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCellFunctorEquiv.lean#L320-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCellFunctorEquiv.lean#L320-L321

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

theorem P2M_GlobalTheory_CellFirstDet_prod__val_6416faa5877d (φ : ProdSp χ₁ χ₂ u v) (x y : GL (Fin (u + v)) k) :
    (prod₂ (detRep (Fin u) (χ₁ * absPow k (1 / 2))) (detRep (Fin v) χ₂) x φ).1.1 y = φ.1.1 (y * x) := by sorry

alias «GlobalTheory».«CellFirstDet».«prod₂_val» := P2M_GlobalTheory_CellFirstDet_prod__val_6416faa5877d
