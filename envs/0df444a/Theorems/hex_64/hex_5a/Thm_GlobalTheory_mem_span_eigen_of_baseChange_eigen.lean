-- Prove2me | Theorems.hex_64.hex_5a.Thm_GlobalTheory_mem_span_eigen_of_baseChange_eigen
-- name    : GlobalTheory.mem_span_eigen_of_baseChange_eigen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:33:56.744216+00:00
-- url     : https://prove2.me/theorems/645a7cf8-e570-4ae4-ba9c-dfde1514ec8f
-- title:
--   Global Theory: mem span eigen of base Change eigen
-- statement:
--   The Global Theory construction uses the mem span eigen of base Change eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSpanEigenOfBaseChangeEigen.lean#L7-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemSpanEigenOfBaseChangeEigen.lean#L7-L73

import Mathlib
import Definitions.hex_b0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSpanEigenOfBaseChangeEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.mem_span_eigen_of_baseChange_eigen (l : ℕ) [Fact l.Prime] (M S : Type) [AddCommGroup M]
    [Module ℤ_[l] M] (B : Submodule ℤ_[l] M) [Module.Free ℤ_[l] B]
    (g : S → Module.End ℤ_[l] M) (χ : S → ℤ_[l]) (hB : ∀ s, ∀ b ∈ B, g s b ∈ B)
    (x : PadicAlgCl l ⊗[ℤ_[l]] M)
    (hx : x ∈ LinearMap.range (LinearMap.baseChange (PadicAlgCl l) B.subtype))
    (he : ∀ s, LinearMap.baseChange (PadicAlgCl l) (g s) x
      = algebraMap ℤ_[l] (PadicAlgCl l) (χ s) • x) :
    x ∈ Submodule.span (PadicAlgCl l)
      {y | ∃ b ∈ B, (∀ s, g s b = χ s • b) ∧ y = (1 : PadicAlgCl l) ⊗ₜ[ℤ_[l]] b} := by sorry
