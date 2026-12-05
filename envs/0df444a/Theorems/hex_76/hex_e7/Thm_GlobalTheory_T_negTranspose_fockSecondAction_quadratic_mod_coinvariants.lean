-- Prove2me | Theorems.hex_76.hex_e7.Thm_GlobalTheory_T_negTranspose_fockSecondAction_quadratic_mod_coinvariants
-- name    : GlobalTheory.T.negTranspose_fockSecondAction_quadratic_mod_coinvariants
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:37:27.827951+00:00
-- url     : https://prove2.me/theorems/76e7c9da-adbd-5fc6-9692-ee9fad24ff63
-- title:
--   T: neg Transpose fock Second Action quadratic mod coinvariants
-- statement:
--   The T construction uses the neg Transpose fock Second Action quadratic mod coinvariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegTransposeFockSecondActionQuadraticModCoinvariStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegTransposeFockSecondActionQuadraticModCoinvariStatement.lean#L7-L8

import Mathlib
import Definitions.hex_49.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvari
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_ca.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvariStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.negTranspose_fockSecondAction_quadratic_mod_coinvariants : ∀ (P Q R S : ℕ) (x : ℂ), ∃ α β : ℂ, ∀ a b f, qop (negT (units (fockAct2 P Q R S))) α β a b f ∈ coinv P Q R S x := by sorry
