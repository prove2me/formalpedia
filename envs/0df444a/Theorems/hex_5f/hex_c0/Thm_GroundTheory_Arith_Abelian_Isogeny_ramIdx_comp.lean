-- Prove2me | Theorems.hex_5f.hex_c0.Thm_GroundTheory_Arith_Abelian_Isogeny_ramIdx_comp
-- name    : GroundTheory.Arith.Abelian.Isogeny.ramIdx_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:24:33.527367+00:00
-- url     : https://prove2.me/theorems/5fc0be99-f1f8-59ed-914a-ab87a14d6967
-- title:
--   Isogeny: ram Idx comp
-- statement:
--   The Isogeny construction uses the ram Idx comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyValuation.lean#L347-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyValuation.lean#L347-L352

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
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
  IsDedekindDomain WithZero IntermediateField
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F]
variable [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F} [E.IsElliptic]
  [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.ramIdx_comp (ψ : Isogeny E' E'') (φ : Isogeny E E') :
    (ψ.comp φ).ramIdx = ψ.ramIdx * φ.ramIdx := by sorry
