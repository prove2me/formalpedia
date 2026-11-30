-- Prove2me | Theorems.hex_ce.hex_8f.Thm_GroundTheory_Global_RationalSymbol_apply_eq_of_pow_eq_one_of_forall_prime_pow
-- name    : GroundTheory.Global.RationalSymbol.apply_eq_of_pow_eq_one_of_forall_prime_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:37:38.965569+00:00
-- url     : https://prove2.me/theorems/ce8fea6e-9ad9-5a21-b46b-1f776e19f87e
-- title:
--   Rational Symbol: apply eq of pow eq one of forall prime pow
-- statement:
--   The Rational Symbol construction uses the apply eq of pow eq one of forall prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L246-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalDiagonal.lean#L246-L267

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup

theorem GroundTheory.Global.RationalSymbol.apply_eq_of_pow_eq_one_of_forall_prime_pow {L : Type*} [Field L] [CharZero L] (σ : L ≃ₐ[ℚ] L)
    (hσ : ∀ p k : ℕ, p.Prime → ∀ ζ : L, ζ ^ (p ^ k) = 1 → σ ζ = ζ) {n : ℕ} (hn : n ≠ 0) {ζ : L}
    (hζ : ζ ^ n = 1) : σ ζ = ζ := by sorry
