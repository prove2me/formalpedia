-- Prove2me | Theorems.hex_c7.hex_74.Thm_GlobalTheory_finite_monic_coeff_bdd_mul_isIntegral
-- name    : GlobalTheory.finite_monic_coeff_bdd_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:30.78813+00:00
-- url     : https://prove2.me/theorems/c774b71d-1273-56c1-9020-7f2216821f42
-- title:
--   Global Theory: finite monic coeff bdd mul is Integral
-- statement:
--   The Global Theory construction uses the finite monic coeff bdd mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFinOpenSubBaseChange.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFinOpenSubBaseChange.lean#L11-L37

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_40.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinOpenSubBaseChange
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
open GlobalTheory
open Matrix NumberField
open scoped TensorProduct Classical

theorem GlobalTheory.finite_monic_coeff_bdd_mul_isIntegral (K : Type) [Field K] [NumberField K]
    (d D : ℕ) (B : ℝ) (hD : 0 < D) :
    {P : Polynomial K | P.Monic ∧ P.natDegree ≤ d ∧ ∀ k, IsIntegral ℤ ((D : K) * P.coeff k) ∧
      ∀ φ : K →+* ℂ, ‖φ (P.coeff k)‖ ≤ B}.Finite := by sorry
