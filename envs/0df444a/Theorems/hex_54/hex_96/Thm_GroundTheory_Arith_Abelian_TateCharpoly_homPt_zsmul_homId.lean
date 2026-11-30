-- Prove2me | Theorems.hex_54.hex_96.Thm_GroundTheory_Arith_Abelian_TateCharpoly_homPt_zsmul_homId
-- name    : GroundTheory.Arith.Abelian.TateCharpoly.homPt_zsmul_homId
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:38.578665+00:00
-- url     : https://prove2.me/theorems/5496def9-ca0a-5fbb-b98d-6a8aa9829cd6
-- title:
--   Tate Charpoly: hom Pt zsmul hom Id
-- statement:
--   The Tate Charpoly construction uses the hom Pt zsmul hom Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateCharpoly.lean#L41-L44

import Mathlib
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
import Definitions.hex_a6.hex_7b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairingTate
import Definitions.hex_98.hex_0a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateCharpoly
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
open Polynomial WeierstrassCurve PadicInt
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F]
open GroundTheory.Arith.Abelian.TateCharpoly
variable {E E' E'' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]

theorem GroundTheory.Arith.Abelian.TateCharpoly.homPt_zsmul_homId (n : ℤ) (P : E.toAffine.Point) :
    homPt (n • (homId : isogEnd E)) P = n • P := by sorry
