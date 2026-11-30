-- Prove2me | Theorems.hex_59.hex_ed.Thm_GlobalTheory_ClosedClass_eq_zero_of_isNilpotent
-- name    : GlobalTheory.ClosedClass.eq_zero_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:27.006497+00:00
-- url     : https://prove2.me/theorems/59ed796c-62d0-57c0-80b9-b39bcd0c5961
-- title:
--   Closed Class: eq zero of is Nilpotent
-- statement:
--   The Closed Class construction uses the eq zero of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean#L20-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean#L20-L64

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyEqOfAevalOfLinearIndependent
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
import Definitions.hex_32.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRatAlgebraDecompFactorwise
import Definitions.hex_65.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugacyClassClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.ClosedClass
variable (S F B : Type) [Field S] [Algebra ℚ S] [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [Ring B]
  [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] [FiniteDimensional F B]

theorem GlobalTheory.ClosedClass.eq_zero_of_isNilpotent (n : ℕ) (x₀ : B) (hsep : (minpoly F x₀).Separable)
    (hdeg : (minpoly F x₀).natDegree = n) (c : Fin n → S ⊗[ℚ] F)
    (h : IsNilpotent (∑ j, cen S F B (c j) * ((1 : S) ⊗ₜ[ℚ] x₀) ^ (j : ℕ))) : c = 0 := by sorry
