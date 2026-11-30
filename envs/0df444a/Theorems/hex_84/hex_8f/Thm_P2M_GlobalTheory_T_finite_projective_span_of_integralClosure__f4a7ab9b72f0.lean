-- Prove2me | Theorems.hex_84.hex_8f.Thm_P2M_GlobalTheory_T_finite_projective_span_of_integralClosure__f4a7ab9b72f0
-- name    : P2M_GlobalTheory_T_finite_projective_span_of_integralClosure__f4a7ab9b72f0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:55:53.024217+00:00
-- url     : https://prove2.me/theorems/848f15fa-57dc-528f-82eb-bb1ebb65f329
-- title:
--   P2 M Global Theory T finite projective span of integral Closure  f4a7ab9b72f0: P2 M Global Theory T finite projective span of integral Closure  f4a7ab9b72f0
-- statement:
--   The P2 M Global Theory T finite projective span of integral Closure  f4a7ab9b72f0 construction uses the P2 M Global Theory T finite projective span of integral Closure  f4a7ab9b72f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteProjectiveSpanOfIntegralClosureStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteProjectiveSpanOfIntegralClosureStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveSpanOfIntegralClosure
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_7d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveSpanOfIntegralClosureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finite_projective_span_of_integralClosure__f4a7ab9b72f0 : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K] (A : Subalgebra k F) (B : Subalgebra k K), (∀ y : K, y ∈ B ↔ y ∈ integralClosure A K) → Module.Finite A (integralClosure A K) → Module.Projective A (integralClosure A K) → ∀ (W : Type) [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W] (S : Set W), (∀ c ∈ B, ∀ w ∈ S, (c : K) • w ∈ S) → Module.Finite B (Submodule.span B S) → Module.Projective B (Submodule.span B S) → Module.Finite A (Submodule.span A S) ∧ Module.Projective A (Submodule.span A S) := by sorry

alias «GlobalTheory».«T».«finite_projective_span_of_integralClosure'» := P2M_GlobalTheory_T_finite_projective_span_of_integralClosure__f4a7ab9b72f0
