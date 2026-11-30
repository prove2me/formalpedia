-- Prove2me | Theorems.hex_8c.hex_f1.Thm_GroundTheory_Arith_Abelian_weilPairing_mul
-- name    : GroundTheory.Arith.Abelian.weilPairing_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:31:43.045964+00:00
-- url     : https://prove2.me/theorems/8cf1e2d1-493e-543e-a967-1e8e4c456f7b
-- title:
--   Abelian: weil Pairing mul
-- statement:
--   The Abelian construction uses the weil Pairing mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L303-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L303-L326

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine AddSubgroup
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
variable {W}
variable (W)
variable {W}

theorem GroundTheory.Arith.Abelian.weilPairing_mul {m n : ℕ} (hmn : ((m * n : ℕ) : F) ≠ 0) {S T : W.toAffine.Point}
    (hS : (m * n) • S = 0) (hT : n • T = 0) :
    weilPairing W (m * n) S T = weilPairing W n (m • S) T := by sorry
