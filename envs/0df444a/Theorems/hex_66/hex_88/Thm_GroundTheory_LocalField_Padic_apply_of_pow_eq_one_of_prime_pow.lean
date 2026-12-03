-- Prove2me | Theorems.hex_66.hex_88.Thm_GroundTheory_LocalField_Padic_apply_of_pow_eq_one_of_prime_pow
-- name    : GroundTheory.LocalField.Padic.apply_of_pow_eq_one_of_prime_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:12:59.52194+00:00
-- url     : https://prove2.me/theorems/66883233-2849-5000-9d88-85db39c38444
-- title:
--   Padic: apply of pow eq one of prime pow
-- statement:
--   The Padic construction uses the apply of pow eq one of prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L349-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L349-L383

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra ℚ_[p] Ω] [IsSepClosure ℚ_[p] Ω]

theorem GroundTheory.LocalField.Padic.apply_of_pow_eq_one_of_prime_pow (x : ℚ_[p]ˣ) (u : ℤ_[p]ˣ) (r : ℤ)
    (hx : (x : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ r) {σ : Ω ≃ₐ[ℚ_[p]] Ω}
    (hσ : (σ : TopologicalAbelianization (Ω ≃ₐ[ℚ_[p]] Ω)) = localReciprocityLimit ℚ_[p] Ω x)
    {n : ℕ} {ζ : Ω} (hζ : ζ ^ (p ^ n) = 1) :
    σ ζ = ζ ^ (PadicInt.toZModPow n ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])).val := by sorry
