-- Prove2me | Theorems.hex_c2.hex_0a.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_ordPoint_eq_ite
-- name    : GroundTheory.Arith.Abelian.Isogeny.exists_ordPoint_eq_ite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:03:45.874784+00:00
-- url     : https://prove2.me/theorems/c20a102c-0cae-5387-850f-f9f9a7e6d4ef
-- title:
--   Isogeny: exists ord Point eq ite
-- statement:
--   The Isogeny construction uses the exists ord Point eq ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L184-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/IsogenyRamification.lean#L184-L209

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
open GroundTheory.Arith.Abelian.Isogeny

theorem GroundTheory.Arith.Abelian.Isogeny.exists_ordPoint_eq_ite (S : Finset E.toAffine.Point) :
    ∃ t : E.toAffine.FunctionField, t ≠ 0 ∧
      ∀ T ∈ S, ordPoint E T t = if T = 0 then 1 else 0 := by sorry
