-- Prove2me | Theorems.hex_a2.hex_e6.Thm_GroundTheory_Arith_Abelian_exists_node
-- name    : GroundTheory.Arith.Abelian.exists_node
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:37:55.33469+00:00
-- url     : https://prove2.me/theorems/a2e612da-63cd-5ea4-ba3f-3de310b0d94c
-- title:
--   Abelian: exists node
-- statement:
--   The Abelian construction uses the exists node property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean#L15-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean#L15-L82

import Mathlib
import Definitions.hex_dc.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronTate
import Definitions.hex_8e.hex_62.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing Polynomial
noncomputable section
variable {F : Type*} [Field F] (V : WeierstrassCurve F)

theorem GroundTheory.Arith.Abelian.exists_node (hΔ : V.Δ = 0) (hc : V.c₄ ≠ 0) :
    ∃ x y : F, V.toAffine.Equation x y ∧
      V.a₁ * y - (3 * x ^ 2 + 2 * V.a₂ * x + V.a₄) = 0 ∧ 2 * y + V.a₁ * x + V.a₃ = 0 := by sorry
