-- Prove2me | Theorems.hex_aa.hex_cc.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_eq_insepDeg_mul
-- name    : GroundTheory.Arith.Abelian.Isogeny.degree_eq_insepDeg_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:05:14.305441+00:00
-- url     : https://prove2.me/theorems/aacceac1-99c9-56b1-b16f-9afa2bbae592
-- title:
--   Isogeny: degree eq insep Deg mul
-- statement:
--   The Isogeny construction uses the degree eq insep Deg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean#L159-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean#L159-L163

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

theorem GroundTheory.Arith.Abelian.Isogeny.degree_eq_insepDeg_mul (φ : Isogeny E E') :
    φ.degree = φ.insepDeg * Nat.card φ.pointHom.ker := by sorry
