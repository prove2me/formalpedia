-- Prove2me | Theorems.hex_8c.hex_6f.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_of_exact
-- name    : GlobalTheory.FiniteLengthCommutant.finiteDimensional_of_exact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:02.693915+00:00
-- url     : https://prove2.me/theorems/8c6f5c4a-139c-46ac-9711-7b7f92630faa
-- title:
--   Finite Length Commutant: finite Dimensional of exact
-- statement:
--   The Finite Length Commutant construction uses the finite Dimensional of exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L130-L136

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem GlobalTheory.FiniteLengthCommutant.finiteDimensional_of_exact {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ A] [FiniteDimensional ℂ C] (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C)
    (h : ∀ b, g b = 0 → ∃ a, f a = b) : FiniteDimensional ℂ B := by sorry
