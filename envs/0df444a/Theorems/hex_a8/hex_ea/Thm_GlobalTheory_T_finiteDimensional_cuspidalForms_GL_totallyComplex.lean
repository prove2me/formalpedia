-- Prove2me | Theorems.hex_a8.hex_ea.Thm_GlobalTheory_T_finiteDimensional_cuspidalForms_GL_totallyComplex
-- name    : GlobalTheory.T.finiteDimensional_cuspidalForms_GL_totallyComplex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:19:24.614587+00:00
-- url     : https://prove2.me/theorems/a8ea0727-66d0-579f-bc79-eb3885198f04
-- title:
--   T: finite Dimensional cuspidal Forms GL totally Complex
-- statement:
--   The T construction uses the finite Dimensional cuspidal Forms GL totally Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspidalFormsGLTotallyComplexStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspidalFormsGLTotallyComplexStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspidalFormsGLTotallyComplex
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspidalFormsGLTotallyComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_cuspidalForms_GL_totallyComplex : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∀ (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ N : ℕ, ∀ V : Submodule ℂ (Sm E a), V ≤ Submodule.span ℂ (GlobalTheory.HCF.formsGL E a L W X N) → (∀ φ ∈ V, IsCuspidal φ.1) → FiniteDimensional ℂ V := by sorry
