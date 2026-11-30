-- Prove2me | Theorems.hex_c1.hex_00.Thm_GlobalTheory_CompanionTheory_QuadFin_exists_eq_add_mul_of_mem_adjoin
-- name    : GlobalTheory.CompanionTheory.QuadFin.exists_eq_add_mul_of_mem_adjoin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:42.524809+00:00
-- url     : https://prove2.me/theorems/c1005c54-87e8-57c1-9651-4254b3232904
-- title:
--   Quad Fin: exists eq add mul of mem adjoin
-- statement:
--   The Quad Fin construction uses the exists eq add mul of mem adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FinitePrimesSumSquaresZero.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FinitePrimesSumSquaresZero.lean#L7-L26

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_c3.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FinitePrimesSumSquaresZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuadFin

theorem GlobalTheory.CompanionTheory.QuadFin.exists_eq_add_mul_of_mem_adjoin {E : Type*} [Field E] [Algebra ℚ E] (x : E) (c : ℚ)
    (hx : x ^ 2 = algebraMap ℚ E c) {y : E} (hy : y ∈ IntermediateField.adjoin ℚ {x}) :
    ∃ a b : ℚ, y = algebraMap ℚ E a + algebraMap ℚ E b * x := by sorry
