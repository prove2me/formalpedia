-- Prove2me | Theorems.hex_a0.hex_51.Thm_P2M_GlobalTheory_T_mem_span_eigen_of_baseChange_eigen__07936ad29348
-- name    : P2M_GlobalTheory_T_mem_span_eigen_of_baseChange_eigen__07936ad29348
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:10.340499+00:00
-- url     : https://prove2.me/theorems/a0513d34-f4f3-4d3f-9d0b-5d7aaa0f68eb
-- title:
--   P2 M Global Theory T mem span eigen of base Change eigen  07936ad29348: P2 M Global Theory T mem span eigen of base Change eigen  07936ad29348
-- statement:
--   The P2 M Global Theory T mem span eigen of base Change eigen  07936ad29348 construction uses the P2 M Global Theory T mem span eigen of base Change eigen  07936ad29348 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSpanEigenOfBaseChangeEigenStatement.lean#L5-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSpanEigenOfBaseChangeEigenStatement.lean#L5-L10

import Mathlib
import Definitions.hex_b0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSpanEigenOfBaseChangeEigen
import Mathlib
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSpanEigenOfBaseChangeEigenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_mem_span_eigen_of_baseChange_eigen__07936ad29348 : ∀ (l : ℕ) [Fact l.Prime] (M S : Type) [AddCommGroup M] [Module ℤ_[l] M] (B : Submodule ℤ_[l] M) [Module.Free ℤ_[l] B]
  (g : S → Module.End ℤ_[l] M) (χ : S → ℤ_[l]), (∀ s, ∀ b ∈ B, g s b ∈ B) →
  ∀ x ∈ LinearMap.range (LinearMap.baseChange (PadicAlgCl l) B.subtype),
  (∀ s, LinearMap.baseChange (PadicAlgCl l) (g s) x = algebraMap ℤ_[l] (PadicAlgCl l) (χ s) • x) →
  x ∈ Submodule.span (PadicAlgCl l) {y | ∃ b ∈ B, (∀ s, g s b = χ s • b) ∧ y = (1 : PadicAlgCl l) ⊗ₜ[ℤ_[l]] b} := by sorry

alias «GlobalTheory».«T».«mem_span_eigen_of_baseChange_eigen'» := P2M_GlobalTheory_T_mem_span_eigen_of_baseChange_eigen__07936ad29348
