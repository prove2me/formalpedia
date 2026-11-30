-- Prove2me | Theorems.hex_69.hex_17.Thm_GroundTheory_Arith_Abelian_point_kind
-- name    : GroundTheory.Arith.Abelian.point_kind
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:09:31.992295+00:00
-- url     : https://prove2.me/theorems/69178053-edd2-5d1c-a343-76e2900967d7
-- title:
--   Abelian: point kind
-- statement:
--   The Abelian construction uses the point kind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L485-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L485-L533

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

theorem GroundTheory.Arith.Abelian.point_kind {ℓ ν x y : 𝒪} (hq : q ≠ 0) (hℓ : π ∣ ℓ) (hℓe : IsUnit (ℓ + e))
    (h : y * (y + e * x) = x ^ 3 + q) (l : y = ℓ * x + ν) :
    (v y < v (y + e * x) ∧ v y = v ν ∧ v x = v ν) ∨
      (v (y + e * x) ≤ v y ∧ v (y + e * x) = min (v x) (v ν)) := by sorry
