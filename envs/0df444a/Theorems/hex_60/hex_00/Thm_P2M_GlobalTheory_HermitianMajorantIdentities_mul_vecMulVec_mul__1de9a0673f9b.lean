-- Prove2me | Theorems.hex_60.hex_00.Thm_P2M_GlobalTheory_HermitianMajorantIdentities_mul_vecMulVec_mul__1de9a0673f9b
-- name    : P2M_GlobalTheory_HermitianMajorantIdentities_mul_vecMulVec_mul__1de9a0673f9b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:25.131539+00:00
-- url     : https://prove2.me/theorems/6000f1bb-1ad0-5351-847f-988c613a3c69
-- title:
--   P2 M Global Theory Hermitian Majorant Identities mul vec Mul Vec mul  1de9a0673f9b: P2 M Global Theory Hermitian Majorant Identities mul vec Mul Vec mul  1de9a0673f9b
-- statement:
--   The P2 M Global Theory Hermitian Majorant Identities mul vec Mul Vec mul  1de9a0673f9b construction uses the P2 M Global Theory Hermitian Majorant Identities mul vec Mul Vec mul  1de9a0673f9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefMajorantOfPositiveIndexOne.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosDefMajorantOfPositiveIndexOne.lean#L8-L13

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_cb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefMajorantOfPositiveIndexOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKTrip
open GlobalTheory GlobalTheory.HermitianMajorantIdentities

theorem P2M_GlobalTheory_HermitianMajorantIdentities_mul_vecMulVec_mul__1de9a0673f9b {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    A * vecMulVec u v * B = vecMulVec (A *ᵥ u) (v ᵥ* B) := by sorry

alias «GlobalTheory».«HermitianMajorantIdentities».«mul_vecMulVec_mul'» := P2M_GlobalTheory_HermitianMajorantIdentities_mul_vecMulVec_mul__1de9a0673f9b
