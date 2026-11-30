-- Prove2me | Theorems.hex_cc.hex_4e.Thm_GlobalTheory_CompanionTheory_Ggeo_exists_numerator_of_mem_adjoin_insert_inv
-- name    : GlobalTheory.CompanionTheory.Ggeo.exists_numerator_of_mem_adjoin_insert_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:17.396242+00:00
-- url     : https://prove2.me/theorems/cc4ecc4f-6cb4-4c74-87e8-8c26f9e65cdf
-- title:
--   Ggeo: exists numerator of mem adjoin insert inv
-- statement:
--   The Ggeo construction uses the exists numerator of mem adjoin insert inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjoinInverseElementForm.lean#L6-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AdjoinInverseElementForm.lean#L6-L31

import Mathlib
import Definitions.hex_66.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinInverseElementForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo

theorem GlobalTheory.CompanionTheory.Ggeo.exists_numerator_of_mem_adjoin_insert_inv :
    ∀ (T : Type) (Ω : Type) [Field Ω] [CharZero Ω] (u : T → Ω) (f : Ω) (S : Subalgebra ℚ Ω),
    S = Algebra.adjoin ℚ (insert f⁻¹ (Set.range u)) → ∀ F : MvPolynomial T ℚ, aeval u F = f → f ≠ 0 → ∀ s : S,
    ∃ (G : MvPolynomial T ℚ) (k : ℕ), (s : Ω) * f ^ k = aeval u G := by sorry
