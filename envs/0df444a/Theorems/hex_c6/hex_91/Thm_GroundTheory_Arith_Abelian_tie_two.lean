-- Prove2me | Theorems.hex_c6.hex_91.Thm_GroundTheory_Arith_Abelian_tie_two
-- name    : GroundTheory.Arith.Abelian.tie_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:07:55.624707+00:00
-- url     : https://prove2.me/theorems/c6915f73-06d8-5f33-939a-775ffd136cc2
-- title:
--   Abelian: tie two
-- statement:
--   The Abelian construction uses the tie two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L340-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L340-L374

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

theorem GroundTheory.Arith.Abelian.tie_two {x y : 𝒪} (he : IsUnit e) (hq : q ≠ 0) (h : y * (y + e * x) = x ^ 3 + q)
    (dy : π ∣ y) (ht : v y = v (y + e * x)) : 2 * v y = v q := by sorry
