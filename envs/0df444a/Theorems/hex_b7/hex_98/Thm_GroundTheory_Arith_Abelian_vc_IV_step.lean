-- Prove2me | Theorems.hex_b7.hex_98.Thm_GroundTheory_Arith_Abelian_vc_IV_step
-- name    : GroundTheory.Arith.Abelian.vc_IV_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:31.109136+00:00
-- url     : https://prove2.me/theorems/b798020e-7fbb-5b04-9b52-a831530b7aea
-- title:
--   Abelian: vc IV step
-- statement:
--   The Abelian construction uses the vc IV step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L71-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L71-L90

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.vc_IV_step (h1 : π ∣ W.a₁) (h2 : π ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π * A₃)
    (h4 : π ^ 2 ∣ W.a₄) (h6 : W.a₆ = π ^ 2 * A₆) {x₁ y₁ Y₁ : 𝒪} (e : W.toAffine.Equation x₁ y₁)
    (dx : π ∣ x₁) (hy : y₁ = π * Y₁) (hD : π ∣ 2 * Y₁ + A₃) :
    let W' := (⟨1, 0, 0, y₁⟩ : VariableChange 𝒪) • W
    π ∣ W'.a₁ ∧ π ∣ W'.a₂ ∧ π ^ 2 ∣ W'.a₃ ∧ π ^ 2 ∣ W'.a₄ ∧ π ^ 3 ∣ W'.a₆ := by sorry
