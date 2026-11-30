-- Prove2me | Theorems.hex_8c.hex_e4.Thm_GroundTheory_Arith_Abelian_iota_triple
-- name    : GroundTheory.Arith.Abelian.iota_triple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:33.144135+00:00
-- url     : https://prove2.me/theorems/8ce463e4-5901-5b67-b8fc-e1bb12bfb77a
-- title:
--   Abelian: iota triple
-- statement:
--   The Abelian construction uses the iota triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L537-L579
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L537-L579

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {π : 𝒪}
  (hπ : Irreducible π)
local notation "v" => addVal 𝒪
variable {e q : 𝒪}
include hπ

theorem GroundTheory.Arith.Abelian.iota_triple {ℓ ν x₁ y₁ x₂ y₂ x₃ y₃ : 𝒪} (hq : q ≠ 0) (hℓ : π ∣ ℓ)
    (hℓe : IsUnit (ℓ + e))
    (e₁ : y₁ * (y₁ + e * x₁) = x₁ ^ 3 + q) (e₂ : y₂ * (y₂ + e * x₂) = x₂ ^ 3 + q)
    (e₃ : y₃ * (y₃ + e * x₃) = x₃ ^ 3 + q)
    (dx₁ : π ∣ x₁) (dx₂ : π ∣ x₂) (dx₃ : π ∣ x₃) (dy₁ : π ∣ y₁)
    (l₁ : y₁ = ℓ * x₁ + ν) (l₂ : y₂ = ℓ * x₂ + ν) (l₃ : y₃ = ℓ * x₃ + ν)
    (hv3 : x₁ * x₂ * x₃ = ν ^ 2 - q)
    (hvw : (y₁ + e * x₁) * (y₂ + e * x₂) * (y₃ + e * x₃) = ν ^ 3 - (ℓ + e) ^ 3 * q) :
    iotaN (v q).toNat (v y₁) (v (y₁ + e * x₁)) + iotaN (v q).toNat (v y₂) (v (y₂ + e * x₂)) +
      iotaN (v q).toNat (v y₃) (v (y₃ + e * x₃)) = 0 := by sorry
