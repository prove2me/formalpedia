-- Prove2me | Theorems.hex_a9.hex_e1.Thm_GlobalTheory_Poinc_SumSqFunctional_quadR_pos_rat
-- name    : GlobalTheory.Poinc.SumSqFunctional.quadR_pos_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T15:27:04.497602+00:00
-- url     : https://prove2.me/theorems/a9e104ae-1985-57b6-9fde-d6f652a81dfa
-- title:
--   Sum Sq Functional: quad R pos rat
-- statement:
--   The Sum Sq Functional construction uses the quad R pos rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionalPosOnSquaresEqSumOfSquares.lean#L36-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionalPosOnSquaresEqSumOfSquares.lean#L36-L56

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulEqSumVecMulVecSpanningFamily
import Definitions.hex_2f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionalPosOnSquaresEqSumOfSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.SumSqFunctional
open Matrix

theorem GlobalTheory.Poinc.SumSqFunctional.quadR_pos_rat {r : ℕ} (L : Matrix (Fin r) (Fin r) ℤ)
    (hp : ∀ v : Fin r → ℤ, v ≠ 0 → 0 < v ⬝ᵥ L *ᵥ v) (q : Fin r → ℚ) (hq : q ≠ 0) :
    0 < quadR L (fun i => (q i : ℝ)) := by sorry
