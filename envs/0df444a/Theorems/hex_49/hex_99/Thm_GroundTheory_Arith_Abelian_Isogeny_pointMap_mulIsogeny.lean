-- Prove2me | Theorems.hex_49.hex_99.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_mulIsogeny
-- name    : GroundTheory.Arith.Abelian.Isogeny.pointMap_mulIsogeny
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:40:55.499532+00:00
-- url     : https://prove2.me/theorems/4999dd24-62f2-5077-8537-9cd417ba7219
-- title:
--   Isogeny: point Map mul Isogeny
-- statement:
--   The Isogeny construction uses the point Map mul Isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyPoints.lean#L238-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyPoints.lean#L238-L242

import Mathlib
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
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
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.pointMap_mulIsogeny (n : ℤ) (hn : n ≠ 0) (R : E.toAffine.Point) :
    (mulIsogeny E n hn).pointMap R = n • R := by sorry
