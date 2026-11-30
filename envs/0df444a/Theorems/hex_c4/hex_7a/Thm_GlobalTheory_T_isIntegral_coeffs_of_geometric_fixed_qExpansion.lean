-- Prove2me | Theorems.hex_c4.hex_7a.Thm_GlobalTheory_T_isIntegral_coeffs_of_geometric_fixed_qExpansion
-- name    : GlobalTheory.T.isIntegral_coeffs_of_geometric_fixed_qExpansion
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:19:21.780154+00:00
-- url     : https://prove2.me/theorems/c47a37b0-7c71-5412-87ec-9c938abe6c99
-- title:
--   T: is Integral coeffs of geometric fixed q Expansion
-- statement:
--   The T construction uses the is Integral coeffs of geometric fixed q Expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralCoeffsOfGeometricFixedQExpansionStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralCoeffsOfGeometricFixedQExpansionStatement.lean#L7-L10

import Mathlib
import Definitions.hex_a5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralCoeffsOfGeometricFixedQExpansion
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralCoeffsOfGeometricFixedQExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegral_coeffs_of_geometric_fixed_qExpansion : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
  ∀ (T : Tower p Ω) (N : ℕ) (c : ℕ → Ω), (∀ j, ∀ g ∈ Ggeo p Ω, g (c j) = c j) →
    IsInt p (∑ j ∈ Finset.range (p ^ N), c j * T.qq N ^ j) → ∀ j < p ^ N, IsInt p (c j) := by sorry
