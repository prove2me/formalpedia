-- Prove2me | Theorems.hex_98.hex_b0.Thm_P2M_GlobalTheory_DetIndProd_detInd_equiv_prod__1f853d6c8bdb
-- name    : P2M_GlobalTheory_DetIndProd_detInd_equiv_prod__1f853d6c8bdb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:58.951677+00:00
-- url     : https://prove2.me/theorems/98b07a90-bdbf-5cf6-9fda-a8ef74f05b23
-- title:
--   P2 M Global Theory Det Ind Prod det Ind equiv prod  1f853d6c8bdb: P2 M Global Theory Det Ind Prod det Ind equiv prod  1f853d6c8bdb
-- statement:
--   The P2 M Global Theory Det Ind Prod det Ind equiv prod  1f853d6c8bdb construction uses the P2 M Global Theory Det Ind Prod det Ind equiv prod  1f853d6c8bdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantInducedRepEquivProduct.lean#L16-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantInducedRepEquivProduct.lean#L16-L40

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnif
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
import Definitions.hex_a9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantInducedRepEquivProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
noncomputable section
open GlobalTheory GlobalTheory.DetIndProd
open GlobalTheory.ThK.MidJac GlobalTheory.RankFibre GlobalTheory.DetIndScal

theorem P2M_GlobalTheory_DetIndProd_detInd_equiv_prod__1f853d6c8bdb : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ),
    Nonempty ((GlobalTheory.ThK.MidJac.detInd a a' χ₁ χ₂).Equiv (prod₂ (detRep (Fin a) χ₁) (detRep (Fin a') χ₂))) := by sorry

alias «GlobalTheory».«DetIndProd».«detInd_equiv_prod₂» := P2M_GlobalTheory_DetIndProd_detInd_equiv_prod__1f853d6c8bdb
