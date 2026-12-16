-- Prove2me | Theorems.hex_a9.hex_0d.Thm_GlobalTheory_T_finiteDimensional_cuspForms_fixedLevel_Ktypes
-- name    : GlobalTheory.T.finiteDimensional_cuspForms_fixedLevel_Ktypes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:52:01.385312+00:00
-- url     : https://prove2.me/theorems/a90d5600-d6da-5722-b729-1e52ee685aaa
-- title:
--   T: finite Dimensional cusp Forms fixed Level Ktypes
-- statement:
--   The T construction uses the finite Dimensional cusp Forms fixed Level Ktypes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspFormsFixedLevelKtypesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspFormsFixedLevelKtypesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_86.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsFixedLevelKtypes
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_ba.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspFormsFixedLevelKtypesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDimensional_cuspForms_fixedLevel_Ktypes : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) (ν : Measure (Lie E a)), ν.IsAddHaarMeasure → ∀ α : Lie E a → ℂ, IsTest (invSet E a) α → (∀ φ ∈ formsGL E a L W {χ} N, smoothing ν α φ.1 = φ.1) → FiniteDimensional ℂ (Submodule.span ℂ {φ | φ ∈ formsGL E a L W {χ} N ∧ IsCuspidal φ.1}) := by sorry
