-- Prove2me | Theorems.hex_b8.hex_ee.Thm_GlobalTheory_T_mem_span_rational_kroneckerInvariants
-- name    : GlobalTheory.T.mem_span_rational_kroneckerInvariants
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:28:14.17703+00:00
-- url     : https://prove2.me/theorems/b8eeda14-19f6-50c8-8bea-c30a3eff5be7
-- title:
--   T: mem span rational kronecker Invariants
-- statement:
--   The T construction uses the mem span rational kronecker Invariants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemSpanRationalKroneckerInvariantsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MemSpanRationalKroneckerInvariantsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_94.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRationalKroneckerInvariants
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemSpanRationalKroneckerInvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_span_rational_kroneckerInvariants : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), (∀ σ : ℂ ≃+* ℂ, ∀ g ∈ Γ, g.map σ ∈ Γ) → ∀ (n : ℕ) (l : (Fin n → ι) → ℂ), (∀ g ∈ Γ, l ᵥ* tpow n g = l) → l ∈ Submodule.span ℂ {μ : (Fin n → ι) → ℂ | (∀ g ∈ Γ, μ ᵥ* tpow n g = μ) ∧ ∀ a, ∃ q : ℚ, μ a = q} := by sorry
