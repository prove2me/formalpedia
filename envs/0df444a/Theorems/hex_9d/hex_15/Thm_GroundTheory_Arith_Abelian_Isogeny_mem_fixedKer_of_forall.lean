-- Prove2me | Theorems.hex_9d.hex_15.Thm_GroundTheory_Arith_Abelian_Isogeny_mem_fixedKer_of_forall
-- name    : GroundTheory.Arith.Abelian.Isogeny.mem_fixedKer_of_forall
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:05:27.809826+00:00
-- url     : https://prove2.me/theorems/9d15ff89-c7af-5e33-8a04-a0f7d26e5ece
-- title:
--   Isogeny: mem fixed Ker of forall
-- statement:
--   The Isogeny construction uses the mem fixed Ker of forall property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenySeparable.lean#L104-L108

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

theorem GroundTheory.Arith.Abelian.Isogeny.mem_fixedKer_of_forall (φ : Isogeny E E') {g : E.toAffine.FunctionField}
    (h : ∀ T ∈ φ.pointHom.ker, translate E T g = g) : g ∈ φ.fixedKer := by sorry
