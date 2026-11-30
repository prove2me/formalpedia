-- Prove2me | Theorems.hex_4f.hex_a4.Thm_GlobalTheory_Hk_uOp_heckeT_comm
-- name    : GlobalTheory.Hk.uOp_heckeT_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:24:13.283353+00:00
-- url     : https://prove2.me/theorems/4fa45b46-6028-41bc-ab6c-b38a82490781
-- title:
--   Hk: u Op hecke T comm
-- statement:
--   The Hk construction uses the u Op hecke T comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumRangeMulEq.lean#L137-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumRangeMulEq.lean#L137-L161

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_ca.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiamondMatrixConjMemGamma1InterGamma0Level
import Definitions.hex_b0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatriStatement
import Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumRangeMulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.uOp_heckeT_comm : ∀ (N l q r : ℕ) (k : ℤ) (σ : SL(2, ℤ)), 0 < N → 0 < l → q.Prime → q ∣ N * l →
    r.Prime → ¬ r ∣ N * l → GlobalTheory.Hk.IsDia N l r σ → ∀ f : ModularForm (GlobalTheory.Hk.lev N l) k,
    GlobalTheory.Hk.uOp q (GlobalTheory.Hk.heckeT k r σ ⇑f) = GlobalTheory.Hk.heckeT k r σ (GlobalTheory.Hk.uOp q ⇑f) := by sorry
