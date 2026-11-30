-- Prove2me | Theorems.hex_d1.hex_1f.Thm_GlobalTheory_T_finsum_psiG_mul_star_eq_chG
-- name    : GlobalTheory.T.finsum_psiG_mul_star_eq_chG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:55:39.6728+00:00
-- url     : https://prove2.me/theorems/d11f3756-6346-4a4b-ab84-9b2f4f593d0b
-- title:
--   T: finsum psi G mul star eq ch G
-- statement:
--   The T construction uses the finsum psi G mul star eq ch G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiGPairingEqChGPairingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiGPairingEqChGPairingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiGPairingEqChGPairing
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_d0.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiGPairingEqChGPairingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finsum_psiG_mul_star_eq_chG : ∀ (F : Type) [Field F] [Finite F], ∀ (S : F[X] → ℂ) (n : ℕ) (Y : GL (Fin n) F → ℂ), IsChar ℂ ℂ Y → HFree Y → ∑ᶠ x, psiG S n x * star (Y x) = ∑ᶠ x, chG S n x * star (Y x) := by sorry
