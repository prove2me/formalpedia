-- Prove2me | Theorems.hex_af.hex_50.Thm_GroundTheory_Arith_Abelian_Isogeny_eq_dual_of_comp
-- name    : GroundTheory.Arith.Abelian.Isogeny.eq_dual_of_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:54:41.463781+00:00
-- url     : https://prove2.me/theorems/af50bae8-db35-57bf-b653-71c48c06be4d
-- title:
--   Isogeny: eq dual of comp
-- statement:
--   The Isogeny construction uses the eq dual of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean#L303-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean#L303-L305

import Mathlib
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
import Definitions.hex_a2.hex_a2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobeniusSep
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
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
variable (φ : Isogeny E E')

theorem GroundTheory.Arith.Abelian.Isogeny.eq_dual_of_comp {ψ : Isogeny E' E}
    (h : ψ.comp φ = mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne')) : ψ = φ.dual := by sorry
