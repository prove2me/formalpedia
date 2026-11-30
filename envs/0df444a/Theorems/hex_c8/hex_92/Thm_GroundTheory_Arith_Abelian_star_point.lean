-- Prove2me | Theorems.hex_c8.hex_92.Thm_GroundTheory_Arith_Abelian_star_point
-- name    : GroundTheory.Arith.Abelian.star_point
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:40:59.507647+00:00
-- url     : https://prove2.me/theorems/c892872f-17e5-5146-9fd0-1191d3a62246
-- title:
--   Abelian: star point
-- statement:
--   The Abelian construction uses the star point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L50-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L50-L70

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.star_point (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π ^ 2 * A₃)
    (h4 : π ^ 3 ∣ W.a₄) (h6 : W.a₆ = π ^ 4 * A₆) {x y : 𝒪} (e : W.toAffine.Equation x y)
    (dx : π ∣ x) (dy : π ∣ y) :
    π ^ 2 ∣ x ∧ ∃ Y, y = π ^ 2 * Y ∧ π ∣ Y ^ 2 + A₃ * Y - A₆ := by sorry
