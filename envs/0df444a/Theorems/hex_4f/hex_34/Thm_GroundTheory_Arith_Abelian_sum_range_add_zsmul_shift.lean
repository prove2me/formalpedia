-- Prove2me | Theorems.hex_4f.hex_34.Thm_GroundTheory_Arith_Abelian_sum_range_add_zsmul_shift
-- name    : GroundTheory.Arith.Abelian.sum_range_add_zsmul_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:06:08.115558+00:00
-- url     : https://prove2.me/theorems/4f343390-e829-5828-ad7f-70f9c2acf13c
-- title:
--   Abelian: sum range add zsmul shift
-- statement:
--   The Abelian construction uses the sum range add zsmul shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L212-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/WeilPairing.lean#L212-L224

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
omit [IsAlgClosed F] [W.IsElliptic]

theorem GroundTheory.Arith.Abelian.sum_range_add_zsmul_shift {M : Type*} [AddCommGroup M] (φ : W.toAffine.Point → M) {n : ℕ}
    {T : W.toAffine.Point} (hT : n • T = 0) (Q : W.toAffine.Point) :
    ∑ i ∈ Finset.range n, φ (Q + T + (i : ℤ) • T) = ∑ i ∈ Finset.range n, φ (Q + (i : ℤ) • T) := by sorry
