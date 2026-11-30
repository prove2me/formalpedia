-- Prove2me | Theorems.hex_63.hex_ab.Thm_GroundTheory_Arith_Abelian_algebraMap_poly_ne_zero
-- name    : GroundTheory.Arith.Abelian.algebraMap_poly_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:03:34.800214+00:00
-- url     : https://prove2.me/theorems/63ab3b2a-0a52-544b-bfa8-589142ecaba2
-- title:
--   Abelian: algebra Map poly ne zero
-- statement:
--   The Abelian construction uses the algebra Map poly ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L65-L67

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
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
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)
omit [IsAlgClosed F] [DecidableEq F]

theorem GroundTheory.Arith.Abelian.algebraMap_poly_ne_zero {p : F[X]} (hp : p ≠ 0) :
    algebraMap F[X] E.toAffine.FunctionField p ≠ 0 := by sorry
