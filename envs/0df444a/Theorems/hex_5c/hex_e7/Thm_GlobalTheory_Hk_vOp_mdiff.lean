-- Prove2me | Theorems.hex_5c.hex_e7.Thm_GlobalTheory_Hk_vOp_mdiff
-- name    : GlobalTheory.Hk.vOp_mdiff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:09:38.351307+00:00
-- url     : https://prove2.me/theorems/5ce781b5-5327-59a4-877c-ad6fef6c85df
-- title:
--   Hk: v Op mdiff
-- statement:
--   The Hk construction uses the v Op mdiff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MdifferentiableHeckeOperatorsExplicit.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MdifferentiableHeckeOperatorsExplicit.lean#L27-L32

import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_0f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableHeckeOperatorsExplicit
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

theorem GlobalTheory.Hk.vOp_mdiff {q : ℕ} (hq : 0 < q) {f : ℍ → ℂ} (hf : MDiff f) : MDiff (vOp q f) := by sorry
