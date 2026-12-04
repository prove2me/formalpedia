-- Prove2me | Theorems.hex_53.hex_bc.Thm_GlobalTheory_CompanionTheory_LocalField_exists_norm_fixedField_ker_eq_unit
-- name    : GlobalTheory.CompanionTheory.LocalField.exists_norm_fixedField_ker_eq_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:45:30.440488+00:00
-- url     : https://prove2.me/theorems/53bc1aee-c5d4-5829-aaa0-50f12eba5748
-- title:
--   Local Field: exists norm fixed Field ker eq unit
-- statement:
--   The Local Field construction uses the exists norm fixed Field ker eq unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFromKummerUnramifiedUnit.lean#L10-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormFromKummerUnramifiedUnit.lean#L10-L60

import Mathlib
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_1e.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFromKummerUnramifiedUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalField
open GroundTheory.LocalField

theorem GlobalTheory.CompanionTheory.LocalField.exists_norm_fixedField_ker_eq_unit :
    ∀ {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (N : ℕ), N ≠ 0 → ∀ ξ : Ω,
      IsPrimitiveRoot ξ (Nat.card 𝓀[K] ^ N - 1) →
      ∀ ψ : (Ω ≃ₐ[K] Ω) →* Multiplicative (ZMod N), IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)) →
      (∀ g : Ω ≃ₐ[K] Ω, g ξ = ξ → ψ g = 1) → ∀ U : Kˣ, GroundTheory.LocalField.ord (U : K) = 0 →
      ∃ y : IntermediateField.fixedField ψ.ker, Algebra.norm K y = (U : K) := by sorry
