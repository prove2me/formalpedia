-- Prove2me | Theorems.hex_5a.hex_05.Thm_GlobalTheory_Hk_dia_mul_inv_mem_lev
-- name    : GlobalTheory.Hk.dia_mul_inv_mem_lev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:08:32.021051+00:00
-- url     : https://prove2.me/theorems/5a05281c-e39c-5e2c-8f87-2bc10a7cafd3
-- title:
--   Hk: dia mul inv mem lev
-- statement:
--   The Hk construction uses the dia mul inv mem lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMulInvMemGamma1InterGamma0Level.lean#L7-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DiamondMulInvMemGamma1InterGamma0Level.lean#L7-L48

import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_fd.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMulInvMemGamma1InterGamma0Level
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

theorem GlobalTheory.Hk.dia_mul_inv_mem_lev : ∀ (N l : ℕ) (d : ℤ) (σ τ : SL(2, ℤ)), 0 < N →
    GlobalTheory.Hk.IsDia N l d σ → GlobalTheory.Hk.IsDia N l d τ → τ * σ⁻¹ ∈ GlobalTheory.Hk.lev N l := by sorry
