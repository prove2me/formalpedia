-- Prove2me | Theorems.hex_6f.hex_52.Thm_GroundTheory_Arith_Abelian_translate_coords
-- name    : GroundTheory.Arith.Abelian.translate_coords
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:51:33.660109+00:00
-- url     : https://prove2.me/theorems/6f52f74f-8d2b-55c5-91fd-a066405ed993
-- title:
--   Abelian: translate coords
-- statement:
--   The Abelian construction uses the translate coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L214-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean#L214-L234

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
variable [W.IsElliptic]
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))

theorem GroundTheory.Arith.Abelian.translate_coords {xR yR : F} (hR : W.toAffine.Nonsingular xR yR) :
    translate W (.some xR yR hR) (genX W) =
        ((genY W - ι yR) / (genX W - ι xR)) ^ 2 + ι W.a₁ * ((genY W - ι yR) / (genX W - ι xR)) -
          ι W.a₂ - genX W - ι xR ∧
      translate W (.some xR yR hR) (genY W) =
        -((genY W - ι yR) / (genX W - ι xR) * (translate W (.some xR yR hR) (genX W) - genX W) +
          genY W) - ι W.a₁ * translate W (.some xR yR hR) (genX W) - ι W.a₃ := by sorry
