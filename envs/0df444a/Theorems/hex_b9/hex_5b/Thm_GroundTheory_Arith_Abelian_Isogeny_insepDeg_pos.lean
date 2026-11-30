-- Prove2me | Theorems.hex_b9.hex_5b.Thm_GroundTheory_Arith_Abelian_Isogeny_insepDeg_pos
-- name    : GroundTheory.Arith.Abelian.Isogeny.insepDeg_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:05:14.218205+00:00
-- url     : https://prove2.me/theorems/b95b2f7b-89e5-5c11-ab52-5cdec60d9d26
-- title:
--   Isogeny: insep Deg pos
-- statement:
--   The Isogeny construction uses the insep Deg pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean#L165-L167

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.insepDeg_pos (φ : Isogeny E E') : 0 < φ.insepDeg := by sorry
