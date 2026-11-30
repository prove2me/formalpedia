-- Prove2me | Theorems.hex_7e.hex_81.Thm_GlobalTheory_T_finite_monic_bounded_polynomials
-- name    : GlobalTheory.T.finite_monic_bounded_polynomials
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:15:34.196967+00:00
-- url     : https://prove2.me/theorems/7e81be37-5c83-5ab7-a294-ca205a0cee42
-- title:
--   T: finite monic bounded polynomials
-- statement:
--   The T construction uses the finite monic bounded polynomials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMonicBoundedPolynomials.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMonicBoundedPolynomials.lean#L8-L9

import Mathlib
import Definitions.hex_40.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinOpenSubBaseChange
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_23.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicBoundedPolynomials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_monic_bounded_polynomials : ∀ (K : Type) [Field K] [NumberField K] (d D : ℕ) (B : ℝ), 0 < D → {P : Polynomial K | P.Monic ∧ P.natDegree ≤ d ∧ ∀ k, IsIntegral ℤ ((D : K) * P.coeff k) ∧ ∀ φ : K →+* ℂ, ‖φ (P.coeff k)‖ ≤ B}.Finite := by sorry
