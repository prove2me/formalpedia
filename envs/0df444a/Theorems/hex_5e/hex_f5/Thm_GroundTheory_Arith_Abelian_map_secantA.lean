-- Prove2me | Theorems.hex_5e.hex_f5.Thm_GroundTheory_Arith_Abelian_map_secantA
-- name    : GroundTheory.Arith.Abelian.map_secantA
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:06:35.325183+00:00
-- url     : https://prove2.me/theorems/5ef55a79-5282-4f51-ad5c-6f2f221e0fd0
-- title:
--   Abelian: map secant A
-- statement:
--   The Abelian construction uses the map secant A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L151-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L151-L152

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
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {A : Type*} [CommRing A] (V : WeierstrassCurve A)

theorem GroundTheory.Arith.Abelian.map_secantA {B : Type*} [CommRing B] (f : A →+* B) (l n : A) :
    f (secantA V l n) = secantA (V.map f) (f l) (f n) := by sorry
