-- Prove2me | Theorems.hex_69.hex_16.Thm_GroundTheory_Arith_Abelian_Isogeny_exists_dual
-- name    : GroundTheory.Arith.Abelian.Isogeny.exists_dual
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:52:38.344932+00:00
-- url     : https://prove2.me/theorems/6916d5c8-c89e-528a-b215-6f1bb1ada2dd
-- title:
--   Isogeny: exists dual
-- statement:
--   The Isogeny construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualQuadratic.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualQuadratic.lean#L105-L110

import Mathlib
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_83.hex_96.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualQuadratic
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

theorem GroundTheory.Arith.Abelian.Isogeny.exists_dual (φ : Isogeny E E') :
    ∃ ψ : Isogeny E' E,
      ψ.comp φ = mulIsogeny E φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne') ∧
      φ.comp ψ = mulIsogeny E' φ.degree (Nat.cast_ne_zero.mpr φ.degree_pos.ne') ∧
      ψ.degree = φ.degree := by sorry
