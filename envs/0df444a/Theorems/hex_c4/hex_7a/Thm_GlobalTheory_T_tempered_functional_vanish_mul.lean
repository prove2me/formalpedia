-- Prove2me | Theorems.hex_c4.hex_7a.Thm_GlobalTheory_T_tempered_functional_vanish_mul
-- name    : GlobalTheory.T.tempered_functional_vanish_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:36:50.759803+00:00
-- url     : https://prove2.me/theorems/c47a45bd-bb40-5380-91dc-c4553e1de852
-- title:
--   T: tempered functional vanish mul
-- statement:
--   The T construction uses the tempered functional vanish mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalVanishMulStatement.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TemperedFunctionalVanishMulStatement.lean#L5-L8

import Mathlib
import Definitions.hex_8f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalVanishMul
import Mathlib
import Definitions.hex_8f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalVanishMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tempered_functional_vanish_mul : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (T : SchwartzMap V ℂ →L[ℂ] ℂ)
    (g : SchwartzMap V ℂ), (∀ (ξ : V →L[ℝ] ℝ) (h : SchwartzMap V ℂ), (∀ x, h x = Complex.exp ((ξ x : ℂ) * Complex.I) * g x) → T h = 0) →
    ∀ (ψ h : SchwartzMap V ℂ), (∀ x, h x = g x * ψ x) → T h = 0 := by sorry
