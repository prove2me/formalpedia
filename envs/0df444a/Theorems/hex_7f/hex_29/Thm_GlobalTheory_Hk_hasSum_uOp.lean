-- Prove2me | Theorems.hex_7f.hex_29.Thm_GlobalTheory_Hk_hasSum_uOp
-- name    : GlobalTheory.Hk.hasSum_uOp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:58.668026+00:00
-- url     : https://prove2.me/theorems/7f292b9c-82e8-5949-897e-04e0ed44c428
-- title:
--   Hk: has Sum u Op
-- statement:
--   The Hk construction uses the has Sum u Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSumHeckeUOperatorExplicit.lean#L28-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasSumHeckeUOperatorExplicit.lean#L28-L55

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumHeckeUOperatorExplicit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold Real
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.hasSum_uOp (q : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ) (hq0 : 0 < q)
    (hf : ∀ τ : ℍ, HasSum (fun m => a m • Function.Periodic.qParam 1 τ ^ m) (f τ)) (τ : ℍ) :
    HasSum (fun m => a (q * m) • Function.Periodic.qParam 1 τ ^ m) (uOp q f τ) := by sorry
