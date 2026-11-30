-- Prove2me | Theorems.hex_c4.hex_f5.Thm_GlobalTheory_csr_ker_orth_range
-- name    : GlobalTheory.csr_ker_orth_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T22:14:47.037274+00:00
-- url     : https://prove2.me/theorems/c4f53be4-8ad6-4c3b-948b-299fb515246a
-- title:
--   Global Theory: csr ker orth range
-- statement:
--   The Global Theory construction uses the csr ker orth range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAevalOrthogonalRangeUnitarySelfReciprocal.lean#L52-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAevalOrthogonalRangeUnitarySelfReciprocal.lean#L52-L75

import Mathlib
import Definitions.hex_01.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAevalOrthogonalRangeUnitarySelfReciprocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open GlobalTheory

theorem GlobalTheory.csr_ker_orth_range {K : Type} [Field K] (σ : K →+* K) {n : ℕ}
    (γ : Matrix (Fin n) (Fin n) K) (hγ : (γ.map σ)ᵀ * γ = 1) (Q : K[X])
    (hQ : C (σ (Q.coeff 0)) * Q = (Q.map σ).reverse) (x z : Fin n → K)
    (hx : aeval γ Q *ᵥ x = 0) : ∑ k, σ ((aeval γ Q *ᵥ z) k) * x k = 0 := by sorry
