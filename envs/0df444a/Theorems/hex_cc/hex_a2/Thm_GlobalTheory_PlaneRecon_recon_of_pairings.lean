-- Prove2me | Theorems.hex_cc.hex_a2.Thm_GlobalTheory_PlaneRecon_recon_of_pairings
-- name    : GlobalTheory.PlaneRecon.recon_of_pairings
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:50:51.010644+00:00
-- url     : https://prove2.me/theorems/cca238d6-26e9-5081-9ce1-a42973d11f39
-- title:
--   Plane Recon: recon of pairings
-- statement:
--   The Plane Recon construction uses the recon of pairings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementDetNonzero.lean#L9-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicComplementDetNonzero.lean#L9-L44

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_56.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementDetNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.PlaneRecon

theorem GlobalTheory.PlaneRecon.recon_of_pairings {E : Type} [Field E] {n n₁ : ℕ} (x y a b : Fin n → E) (ι C : Matrix (Fin n) (Fin n₁) E)
    (K : Matrix (Fin n₁) (Fin n₁) E) (hn : n = n₁ + 2) (hxa : x ⬝ᵥ a = 1) (hya : y ⬝ᵥ a = 0) (hxb : x ⬝ᵥ b = 0)
    (hyb : y ⬝ᵥ b = -1) (ha : a ᵥ* ι = 0) (hb : b ᵥ* ι = 0) (hx : Cᵀ *ᵥ x = 0) (hy : Cᵀ *ᵥ y = 0)
    (hK : K * (Cᵀ * ι) = 1) :
    Matrix.vecMulVec x a - Matrix.vecMulVec y b + ι * K * Cᵀ = 1 := by sorry
