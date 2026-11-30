-- Prove2me | Theorems.hex_57.hex_a0.Thm_GlobalTheory_iterate_pderiv_monomial_descFactorial
-- name    : GlobalTheory.iterate_pderiv_monomial_descFactorial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:29:11.495673+00:00
-- url     : https://prove2.me/theorems/57a09410-5f45-5da4-8dc3-9350f06e8599
-- title:
--   Global Theory: iterate pderiv monomial desc Factorial
-- statement:
--   The Global Theory construction uses the iterate pderiv monomial desc Factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeHomogeneousBound.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeHomogeneousBound.lean#L7-L18

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
open GlobalTheory

theorem GlobalTheory.iterate_pderiv_monomial_descFactorial {σ : Type*} (i : σ) (n : ℕ) (m : σ →₀ ℕ) (c : ℝ) :
    (pderiv i)^[n] (monomial m c) =
      monomial (m - Finsupp.single i n) (c * ((m i).descFactorial n : ℝ)) := by sorry
