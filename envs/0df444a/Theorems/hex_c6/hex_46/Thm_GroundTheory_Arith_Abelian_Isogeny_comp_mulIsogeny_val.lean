-- Prove2me | Theorems.hex_c6.hex_46.Thm_GroundTheory_Arith_Abelian_Isogeny_comp_mulIsogeny_val
-- name    : GroundTheory.Arith.Abelian.Isogeny.comp_mulIsogeny_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:55:11.712298+00:00
-- url     : https://prove2.me/theorems/c64641cc-cc89-59e6-838a-aadf872a773c
-- title:
--   Isogeny: comp mul Isogeny val
-- statement:
--   The Isogeny construction uses the comp mul Isogeny val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean#L130-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DualIsogenyExists.lean#L130-L139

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

theorem GroundTheory.Arith.Abelian.Isogeny.comp_mulIsogeny_val (φ : Isogeny E E') (n : ℤ) (hn : n ≠ 0) :
    (φ.comp (mulIsogeny E n hn)).1 = n • φ.1 := by sorry
