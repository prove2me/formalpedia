-- Prove2me | Theorems.hex_a8.hex_3f.Thm_GroundTheory_Arith_Abelian_v_cube_add
-- name    : GroundTheory.Arith.Abelian.v_cube_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:07:55.037322+00:00
-- url     : https://prove2.me/theorems/a83fab19-2fd9-5c98-8034-f35c5ff05742
-- title:
--   Abelian: v cube add
-- statement:
--   The Abelian construction uses the v cube add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L313-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplitVal.lean#L313-L320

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

theorem GroundTheory.Arith.Abelian.v_cube_add (z q : 𝒪) :
    (3 * v z < v q → v (z ^ 3 + q) = 3 * v z) ∧ (v q < 3 * v z → v (z ^ 3 + q) = v q) ∧
      (3 * v z = v q → v q ≤ v (z ^ 3 + q)) := by sorry
