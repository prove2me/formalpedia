-- Prove2me | Theorems.hex_8d.hex_12.Thm_GlobalTheory_T_test_function_locally_invariant
-- name    : GlobalTheory.T.test_function_locally_invariant
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T20:59:41.93199+00:00
-- url     : https://prove2.me/theorems/8d1228a3-1117-4a06-bec3-1bbf156cfdb7
-- title:
--   T: test function locally invariant
-- statement:
--   The T construction uses the test function locally invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TestFunctionLocallyInvariantStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TestFunctionLocallyInvariantStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d9.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TestFunctionLocallyInvariant
import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnifConst
import Definitions.hex_32.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TestFunctionLocallyInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.test_function_locally_invariant : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (T : R × R → ℂ), IsTest T → ∃ U ∈ 𝓝 (0 : R), ∀ k : SpecialLinearGroup (Fin 2) R, (∀ i j, ((k : Matrix (Fin 2) (Fin 2) R) - 1) i j ∈ U) → ∀ c u : R, T (c * k 0 0 + u * k 1 0, c * k 0 1 + u * k 1 1) = T (c, u) := by sorry
