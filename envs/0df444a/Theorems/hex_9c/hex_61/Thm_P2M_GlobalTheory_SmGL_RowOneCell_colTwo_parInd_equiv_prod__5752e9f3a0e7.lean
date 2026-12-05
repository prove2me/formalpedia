-- Prove2me | Theorems.hex_9c.hex_61.Thm_P2M_GlobalTheory_SmGL_RowOneCell_colTwo_parInd_equiv_prod__5752e9f3a0e7
-- name    : P2M_GlobalTheory_SmGL_RowOneCell_colTwo_parInd_equiv_prod__5752e9f3a0e7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:43:18.392282+00:00
-- url     : https://prove2.me/theorems/9c613a60-3e20-5519-bd9e-da7dd7dc2598
-- title:
--   P2 M Global Theory Sm GL Row One Cell col Two par Ind equiv prod  5752e9f3a0e7: P2 M Global Theory Sm GL Row One Cell col Two par Ind equiv prod  5752e9f3a0e7
-- statement:
--   The P2 M Global Theory Sm GL Row One Cell col Two par Ind equiv prod  5752e9f3a0e7 construction uses the P2 M Global Theory Sm GL Row One Cell col Two par Ind equiv prod  5752e9f3a0e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnTrue.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicInductionColumnTrue.lean#L11-L40

import Mathlib
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_75.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerEquivUpperSwap
import Definitions.hex_07.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicInductionColumnTrue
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

theorem P2M_GlobalTheory_SmGL_RowOneCell_colTwo_parInd_equiv_prod__5752e9f3a0e7 : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ), Nonempty ((parInd (colPart u v true) (colRep χ₁ χ₂ u v true)).Equiv
      (prod₂ (detRep (Fin u) χ₁) (detRep (Fin v) (χ₂ * absPow k (1 / 2))))) := by sorry

alias «GlobalTheory».«SmGL».«RowOneCell».«colTwo_parInd_equiv_prod₂» := P2M_GlobalTheory_SmGL_RowOneCell_colTwo_parInd_equiv_prod__5752e9f3a0e7
