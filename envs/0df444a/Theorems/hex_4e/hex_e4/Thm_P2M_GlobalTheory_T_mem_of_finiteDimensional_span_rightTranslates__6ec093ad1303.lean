-- Prove2me | Theorems.hex_4e.hex_e4.Thm_P2M_GlobalTheory_T_mem_of_finiteDimensional_span_rightTranslates__6ec093ad1303
-- name    : P2M_GlobalTheory_T_mem_of_finiteDimensional_span_rightTranslates__6ec093ad1303
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:22.529044+00:00
-- url     : https://prove2.me/theorems/4ee45594-d73b-4cec-9e75-deee12286bc7
-- title:
--   P2 M Global Theory T mem of finite Dimensional span right Translates  6ec093ad1303: P2 M Global Theory T mem of finite Dimensional span right Translates  6ec093ad1303
-- statement:
--   The P2 M Global Theory T mem of finite Dimensional span right Translates  6ec093ad1303 construction uses the P2 M Global Theory T mem of finite Dimensional span right Translates  6ec093ad1303 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemOfFiniteDimensionalSpanRightTranslatesStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemOfFiniteDimensionalSpanRightTranslatesStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemOfFiniteDimensionalSpanRightTranslates
import Mathlib
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemOfFiniteDimensionalSpanRightTranslatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_mem_of_finiteDimensional_span_rightTranslates__6ec093ad1303 : ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (R : Subalgebra ℂ (K → ℂ)), (∀ p ∈ R, Continuous p) → (∀ p ∈ R, star p ∈ R) → (∀ x y : K, x ≠ y → ∃ p ∈ R, p x ≠ p y) → (∀ p ∈ R, ∃ (m : ℕ) (a b : Fin m → K → ℂ), (∀ i, a i ∈ R ∧ Continuous (b i)) ∧ ∀ x k, p (x⁻¹ * k) = ∑ i, a i x * b i k) → ∀ f : K → ℂ, Continuous f → FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun x : K => f (x * k))) → f ∈ R := by sorry

alias «GlobalTheory».«T».«mem_of_finiteDimensional_span_rightTranslates'» := P2M_GlobalTheory_T_mem_of_finiteDimensional_span_rightTranslates__6ec093ad1303
