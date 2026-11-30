-- Prove2me | Theorems.hex_b6.hex_fa.Thm_GroundTheory_Arith_Abelian_map_zwPoly
-- name    : GroundTheory.Arith.Abelian.map_zwPoly
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:17:23.483048+00:00
-- url     : https://prove2.me/theorems/b6fa2877-64e5-50ed-896e-e2f929014bc6
-- title:
--   Abelian: map zw Poly
-- statement:
--   The Abelian construction uses the map zw Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L17-L19

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {A : Type*} [CommRing A]

theorem GroundTheory.Arith.Abelian.map_zwPoly {B : Type*} [CommRing B] (f : A →+* B) (W : WeierstrassCurve A) (z w : A) :
    f (zwPoly W z w) = zwPoly (W.map f) (f z) (f w) := by sorry
