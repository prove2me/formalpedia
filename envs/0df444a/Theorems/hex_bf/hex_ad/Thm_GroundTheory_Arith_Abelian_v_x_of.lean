-- Prove2me | Theorems.hex_bf.hex_ad.Thm_GroundTheory_Arith_Abelian_v_x_of
-- name    : GroundTheory.Arith.Abelian.v_x_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:07:58.640131+00:00
-- url     : https://prove2.me/theorems/bfad2a9d-4914-51a7-9dc4-fd79962422dd
-- title:
--   Abelian: v x of
-- statement:
--   The Abelian construction uses the v x of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L327-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L327-L336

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

theorem GroundTheory.Arith.Abelian.v_x_of {x y : 𝒪} (he : IsUnit e) :
    min (v y) (v (y + e * x)) ≤ v x ∧ (v y ≠ v (y + e * x) → v x = min (v y) (v (y + e * x))) := by sorry
