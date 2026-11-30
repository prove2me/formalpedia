-- Prove2me | Theorems.hex_d9.hex_f0.Thm_GlobalTheory_T_pairing_harishChandraInduction_charpolyFunction
-- name    : GlobalTheory.T.pairing_harishChandraInduction_charpolyFunction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:28.955035+00:00
-- url     : https://prove2.me/theorems/d9f05b94-0666-41ab-a212-5362eaf6576e
-- title:
--   T: pairing harish Chandra Induction charpoly Function
-- statement:
--   The T construction uses the pairing harish Chandra Induction charpoly Function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairingHarishChandraInductionCharpolyFunctionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairingHarishChandraInductionCharpolyFunctionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingHarishChandraInductionCharpolyFunction
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingHarishChandraInductionCharpolyFunctionStatement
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

theorem GlobalTheory.T.pairing_harishChandraInduction_charpolyFunction : ∀ (F : Type) [Field F] [Finite F], ∀ (a b n : ℕ), n = a + b → ∀ (α : GL (Fin a) F → ℂ) (β : GL (Fin b) F → ℂ) (S : F[X] → ℂ), (Nat.card (GL (Fin a) F) : ℂ) * (Nat.card (GL (Fin b) F) : ℂ) * ∑ᶠ x, hc a b α β n x * star (chG S n x) = (Nat.card (GL (Fin n) F) : ℂ) * ∑ᶠ x : GL (Fin a) F, ∑ᶠ y : GL (Fin b) F, α x * β y * star (S (Matrix.charpoly (x : Matrix (Fin a) (Fin a) F) * Matrix.charpoly (y : Matrix (Fin b) (Fin b) F))) := by sorry
