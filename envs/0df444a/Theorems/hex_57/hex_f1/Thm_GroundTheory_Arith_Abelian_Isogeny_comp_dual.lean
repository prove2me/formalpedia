-- Prove2me | Theorems.hex_57.hex_f1.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_dual
-- name    : GroundTheory.Arith.Abelian.Isogeny.comp_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:54:48.969317+00:00
-- url     : https://prove2.me/theorems/57f109a6-8c73-5504-b160-9d64f092b037
-- title:
--   Isogeny: comp dual
-- statement:
--   The Isogeny construction uses the comp dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean#L293-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean#L293-L296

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

theorem GroundTheory.Arith.Abelian.Isogeny.comp_dual : φ.comp φ.dual =
    mulIsogeny E' φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne') := by sorry
