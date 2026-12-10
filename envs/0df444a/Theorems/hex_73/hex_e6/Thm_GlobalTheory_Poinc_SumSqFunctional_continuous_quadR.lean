-- Prove2me | Theorems.hex_73.hex_e6.Thm_GlobalTheory_Poinc_SumSqFunctional_continuous_quadR
-- name    : GlobalTheory.Poinc.SumSqFunctional.continuous_quadR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T15:21:45.003096+00:00
-- url     : https://prove2.me/theorems/73e6812d-95ba-5da0-801a-baa5285a20af
-- title:
--   Sum Sq Functional: continuous quad R
-- statement:
--   The Sum Sq Functional construction uses the continuous quad R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionalPosOnSquaresEqSumOfSquares.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionalPosOnSquaresEqSumOfSquares.lean#L21-L22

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

theorem GlobalTheory.Poinc.SumSqFunctional.continuous_quadR {r : ℕ} (L : Matrix (Fin r) (Fin r) ℤ) : Continuous (quadR L) := by sorry
