-- Prove2me | Theorems.hex_54.hex_b1.Thm_GlobalTheory_Twist_Boost_reflectionBoost_matrix_conjTranspose_mul_self
-- name    : GlobalTheory.Twist.Boost.reflectionBoost_matrix_conjTranspose_mul_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:09:30.022214+00:00
-- url     : https://prove2.me/theorems/54b198bf-3a1d-5c6a-b7c8-3e949861328b
-- title:
--   Boost: reflection Boost matrix conj Transpose mul self
-- statement:
--   The Boost construction uses the reflection Boost matrix conj Transpose mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryPositiveBlockColumnEq.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryPositiveBlockColumnEq.lean#L9-L21

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_5e.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPositiveBlockColumnEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Formalism.MainNotions.S Formalism.REAL GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.Twist GlobalTheory.Twist.Boost

theorem GlobalTheory.Twist.Boost.reflectionBoost_matrix_conjTranspose_mul_self {n : ℕ} (e v : Fin n → ℂ) (t c : ℂ) (hee : star e ⬝ᵥ e = 1) (hvv : star v ⬝ᵥ v = 1)
    (hev : star e ⬝ᵥ v = t) (hve : star v ⬝ᵥ e = t) (hc : c * (1 + t) = 1) (hcs : star c = c) :
    (1 - c • vecMulVec (e + v) (star (e + v)) + (2 : ℂ) • vecMulVec v (star e))ᴴ *
      (1 - c • vecMulVec (e + v) (star (e + v)) + (2 : ℂ) • vecMulVec v (star e)) = 1 := by sorry
