-- Prove2me | Theorems.hex_c2.hex_69.Thm_GlobalTheory_T_harishChandra_uniform_smoothing_test_function
-- name    : GlobalTheory.T.harishChandra_uniform_smoothing_test_function
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:18:59.015411+00:00
-- url     : https://prove2.me/theorems/c26973cc-a4a1-56b1-b99d-018f3e37b59e
-- title:
--   T: harish Chandra uniform smoothing test function
-- statement:
--   The T construction uses the harish Chandra uniform smoothing test function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraUniformSmoothingTestFunctionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraUniformSmoothingTestFunctionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunction
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_af.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraUniformSmoothingTestFunctionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory

theorem GlobalTheory.T.harishChandra_uniform_smoothing_test_function : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) (ν : Measure (Lie E a)), ν.IsAddHaarMeasure → ∃ α : Lie E a → ℂ, IsTest (invSet E a) α ∧ ∀ φ ∈ formsGL E a L W {χ} N, smoothing ν α φ.1 = φ.1 := by sorry
