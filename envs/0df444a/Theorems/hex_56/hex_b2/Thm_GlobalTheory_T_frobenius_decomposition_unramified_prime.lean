-- Prove2me | Theorems.hex_56.hex_b2.Thm_GlobalTheory_T_frobenius_decomposition_unramified_prime
-- name    : GlobalTheory.T.frobenius_decomposition_unramified_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:07.796026+00:00
-- url     : https://prove2.me/theorems/56b26c31-038a-532e-9de0-d06145986b68
-- title:
--   T: frobenius decomposition unramified prime
-- statement:
--   The T construction uses the frobenius decomposition unramified prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusDecompositionUnramifiedPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusDecompositionUnramifiedPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrime
import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_decomposition_unramified_prime : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ), p.Prime → Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(p : ℤ)}) → ∃ (Q : HeightOneSpectrum (𝓞 E)) (φ : E ≃ₐ[ℚ] E), ((p : ℕ) : 𝓞 E) ∈ Q.asIdeal ∧ ((p : ℕ) : 𝓞 E) ∉ Q.asIdeal ^ 2 ∧ (∀ x : 𝓞 E, φ • x - x ^ p ∈ Q.asIdeal) ∧ Nat.card (𝓞 E ⧸ Q.asIdeal) = p ^ orderOf φ ∧ (∀ g : E ≃ₐ[ℚ] E, (∀ x : 𝓞 E, g • x ∈ Q.asIdeal ↔ x ∈ Q.asIdeal) ↔ g ∈ Subgroup.zpowers φ) ∧ ∀ Q' : HeightOneSpectrum (𝓞 E), ((p : ℕ) : 𝓞 E) ∈ Q'.asIdeal → ∃ g : E ≃ₐ[ℚ] E, ∀ x : 𝓞 E, x ∈ Q'.asIdeal ↔ g • x ∈ Q.asIdeal := by sorry
