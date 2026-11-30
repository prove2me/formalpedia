-- Prove2me | Theorems.hex_ac.hex_11.Thm_GlobalTheory_T_finite_monic_of_roots_bdd_of_mul_isIntegral
-- name    : GlobalTheory.T.finite_monic_of_roots_bdd_of_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:23:11.883608+00:00
-- url     : https://prove2.me/theorems/ac11f47a-0bc1-59cd-9417-7781497ee655
-- title:
--   T: finite monic of roots bdd of mul is Integral
-- statement:
--   The T construction uses the finite monic of roots bdd of mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMonicRootsBddMulIsIntegralStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteMonicRootsBddMulIsIntegralStatement.lean#L6-L9

import Mathlib
import Definitions.hex_3e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicRootsBddMulIsIntegral
import Mathlib
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicRootsBddMulIsIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_monic_of_roots_bdd_of_mul_isIntegral : ∀ (F : Type) [Field F] [NumberField F] (n N : ℕ) (B : ℝ), 0 < N →
    {P : Polynomial F | P.Monic ∧ P.natDegree = n ∧ ∀ φ : F →+* ℂ, ∀ w ∈ (P.map φ).roots,
      ‖w‖ ≤ B ∧ IsIntegral ℤ ((N : ℂ) * w)}.Finite := by sorry
