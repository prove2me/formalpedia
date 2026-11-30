-- Prove2me | Theorems.hex_c1.hex_74.Thm_GlobalTheory_T_padic_coeff_denominator_bound_of_bounded_roots
-- name    : GlobalTheory.T.padic_coeff_denominator_bound_of_bounded_roots
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:18:59.139936+00:00
-- url     : https://prove2.me/theorems/c17453de-81a0-53d1-95cd-c1b3ba459776
-- title:
--   T: padic coeff denominator bound of bounded roots
-- statement:
--   The T construction uses the padic coeff denominator bound of bounded roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicCoeffDenominatorBoundOfBoundedRootsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicCoeffDenominatorBoundOfBoundedRootsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRoots
import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicCoeffDenominatorBoundOfBoundedRootsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padic_coeff_denominator_bound_of_bounded_roots : ∀ (p : ℕ) [Fact p.Prime] (q : Polynomial ℚ), q.Monic → ∀ k : ℕ, (∀ μ : PadicAlgCl p, (q.map (algebraMap ℚ (PadicAlgCl p))).IsRoot μ → ‖μ‖ ≤ (p : ℝ) ^ k) → ∀ i, ∃ m : ℕ, m.Coprime p ∧ ∃ a : ℤ, ((p ^ (k * q.natDegree) * m : ℕ) : ℚ) * q.coeff i = a := by sorry
