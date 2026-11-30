-- Prove2me | Theorems.hex_6b.hex_3f.Thm_GroundTheory_Arith_Abelian_eq_zero_of_forall_weilPairing_eq_one
-- name    : GroundTheory.Arith.Abelian.eq_zero_of_forall_weilPairing_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:59:32.437241+00:00
-- url     : https://prove2.me/theorems/6b3f368f-745c-5b09-82d2-4c6456411c1e
-- title:
--   Abelian: eq zero of forall weil Pairing eq one
-- statement:
--   The Abelian construction uses the eq zero of forall weil Pairing eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L328-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L328-L350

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

theorem GroundTheory.Arith.Abelian.eq_zero_of_forall_weilPairing_eq_one {n : ℕ} (hn : (n : F) ≠ 0) {T : W.toAffine.Point}
    (hT : n • T = 0) (h : ∀ S : W.toAffine.Point, n • S = 0 → weilPairing W n S T = 1) : T = 0 := by sorry
