-- Prove2me | Theorems.hex_a1.hex_f0.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_hom
-- name    : GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:00.588803+00:00
-- url     : https://prove2.me/theorems/a1f0e246-f843-4b73-9dc4-f6db27b0b25a
-- title:
--   Finite Length Commutant: finite Dimensional hom
-- statement:
--   The Finite Length Commutant construction uses the finite Dimensional hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L155-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L155-L168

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

theorem GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom (N : Type) [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    (hN : IsFiniteLength R N) (M : Type) [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    ∀ [Module ℂ M] [IsScalarTower ℂ R M], Module.rank ℂ M ≤ Cardinal.aleph0 → FiniteDimensional ℂ (M →ₗ[R] N) := by sorry
