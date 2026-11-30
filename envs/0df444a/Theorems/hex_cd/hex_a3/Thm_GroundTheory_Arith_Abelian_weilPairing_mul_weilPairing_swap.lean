-- Prove2me | Theorems.hex_cd.hex_a3.Thm_GroundTheory_Arith_Abelian_weilPairing_mul_weilPairing_swap
-- name    : GroundTheory.Arith.Abelian.weilPairing_mul_weilPairing_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:06:43.9658+00:00
-- url     : https://prove2.me/theorems/cda3d4b9-8986-5c74-8b4d-e0242c119060
-- title:
--   Abelian: weil Pairing mul weil Pairing swap
-- statement:
--   The Abelian construction uses the weil Pairing mul weil Pairing swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L294-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L294-L301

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

theorem GroundTheory.Arith.Abelian.weilPairing_mul_weilPairing_swap {n : ℕ} (hn : (n : F) ≠ 0) {S T : W.toAffine.Point}
    (hS : n • S = 0) (hT : n • T = 0) : weilPairing W n S T * weilPairing W n T S = 1 := by sorry
