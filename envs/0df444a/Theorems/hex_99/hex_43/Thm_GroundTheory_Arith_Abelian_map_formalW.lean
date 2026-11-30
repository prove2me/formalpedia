-- Prove2me | Theorems.hex_99.hex_43.Thm_GroundTheory_Arith_Abelian_map_formalW
-- name    : GroundTheory.Arith.Abelian.map_formalW
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:16:08.681466+00:00
-- url     : https://prove2.me/theorems/99432ce5-12e6-5843-9bfb-cbcccf3d9c1f
-- title:
--   Abelian: map formal W
-- statement:
--   The Abelian construction uses the map formal W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L80-L82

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

theorem GroundTheory.Arith.Abelian.map_formalW {S : Type*} [CommRing S] (f : R →+* S) :
    (formalW W).map f = formalW (W.map f) := by sorry
