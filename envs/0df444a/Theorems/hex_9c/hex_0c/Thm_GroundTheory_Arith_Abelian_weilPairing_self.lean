-- Prove2me | Theorems.hex_9c.hex_0c.Thm_GroundTheory_Arith_Abelian_weilPairing_self
-- name    : GroundTheory.Arith.Abelian.weilPairing_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:00:18.574385+00:00
-- url     : https://prove2.me/theorems/9c0cf8b8-2ddc-5385-acc4-39130b88a89d
-- title:
--   Abelian: weil Pairing self
-- statement:
--   The Abelian construction uses the weil Pairing self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L226-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L226-L292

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

theorem GroundTheory.Arith.Abelian.weilPairing_self {n : ℕ} (hn : (n : F) ≠ 0) {T : W.toAffine.Point} (hT : n • T = 0) :
    weilPairing W n T T = 1 := by sorry
