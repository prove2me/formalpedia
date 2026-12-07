-- Prove2me | Theorems.hex_77.hex_89.Thm_GlobalTheory_CellDetFirst_toCell_surjective
-- name    : GlobalTheory.CellDetFirst.toCell_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:52:59.911478+00:00
-- url     : https://prove2.me/theorems/77894559-2a91-54d7-9b45-0f30ee5f82b2
-- title:
--   Cell Det First: to Cell surjective
-- statement:
--   The Cell Det First construction uses the to Cell surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTwoBlockEquiv.lean#L190-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorTwoBlockEquiv.lean#L190-L212

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_7c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRelParabColEq
import Definitions.hex_71.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepSigmaApplyQuotientStatement
import Definitions.hex_fa.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTwoBlockEquiv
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
open GlobalTheory GlobalTheory.CellDetFirst
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CellDetFirst.toCell_surjective {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₂ : IsSmoothChar χ₂) (u v : ℕ) :
    Function.Surjective (toCell (k := k) (χ₁ := χ₁) hχ₂ u v) := by sorry
