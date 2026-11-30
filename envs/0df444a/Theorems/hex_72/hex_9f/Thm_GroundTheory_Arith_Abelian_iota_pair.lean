-- Prove2me | Theorems.hex_72.hex_9f.Thm_GroundTheory_Arith_Abelian_iota_pair
-- name    : GroundTheory.Arith.Abelian.iota_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:24.576102+00:00
-- url     : https://prove2.me/theorems/729fdd0d-35c2-5eee-a40e-c2564aa965a3
-- title:
--   Abelian: iota pair
-- statement:
--   The Abelian construction uses the iota pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L391-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L391-L481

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

theorem GroundTheory.Arith.Abelian.iota_pair {μ l l' ρ ρ' U U' xP yP xR yR : 𝒪} (he : IsUnit e) (hq : q ≠ 0)
    (hl : IsUnit l) (hl' : IsUnit l') (hU : IsUnit U) (hU' : IsUnit U') (hμ : μ ≠ 0)
    (eP : yP * (yP + e * xP) = xP ^ 3 + q) (eR : yR * (yR + e * xR) = xR ^ 3 + q)
    (dxP : π ∣ xP) (dyP : π ∣ yP) (dyR : π ∣ yR)
    (lP : μ * yP = l * (xP + ρ)) (lP' : μ * (yP + e * xP) = l' * (xP + ρ'))
    (lR : μ * yR = l * (xR + ρ)) (lR' : μ * (yR + e * xR) = l' * (xR + ρ'))
    (pα : μ ^ 2 * (q - ρ ^ 3) = (xP + ρ) * (xR + ρ) * U)
    (pβ : μ ^ 2 * (q - ρ' ^ 3) = (xP + ρ') * (xR + ρ') * U')
    (hll : l' - l = e * μ) (hρρ : l * ρ = l' * ρ') :
    iotaN (v q).toNat (v yP) (v (yP + e * xP)) + iotaN (v q).toNat (v yR) (v (yR + e * xR)) = 0 := by sorry
