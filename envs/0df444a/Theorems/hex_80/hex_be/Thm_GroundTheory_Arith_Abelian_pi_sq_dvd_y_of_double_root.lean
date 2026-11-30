-- Prove2me | Theorems.hex_80.hex_be.Thm_GroundTheory_Arith_Abelian_pi_sq_dvd_y_of_double_root
-- name    : GroundTheory.Arith.Abelian.pi_sq_dvd_y_of_double_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:40:57.111126+00:00
-- url     : https://prove2.me/theorems/80be1116-5c5c-58b3-bc77-54cba0047181
-- title:
--   Abelian: pi sq dvd y of double root
-- statement:
--   The Abelian construction uses the pi sq dvd y of double root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L20-L33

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

theorem GroundTheory.Arith.Abelian.pi_sq_dvd_y_of_double_root {A₁ A₂ A₃ A₄ A₆ : 𝒪} (h1 : W.a₁ = π * A₁) (h2 : W.a₂ = π * A₂)
    (h3 : W.a₃ = π ^ 2 * A₃) (h4 : W.a₄ = π ^ 2 * A₄) (h6 : W.a₆ = π ^ 3 * A₆) {x y X : 𝒪}
    (e : W.toAffine.Equation x y) (hx : x = π * X) (dy : π ∣ y) :
    π ^ 2 ∣ y ∧ π ∣ X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ := by sorry
