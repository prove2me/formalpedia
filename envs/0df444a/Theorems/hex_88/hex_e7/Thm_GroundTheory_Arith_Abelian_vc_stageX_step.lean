-- Prove2me | Theorems.hex_88.hex_e7.Thm_GroundTheory_Arith_Abelian_vc_stageX_step
-- name    : GroundTheory.Arith.Abelian.vc_stageX_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:47:57.446428+00:00
-- url     : https://prove2.me/theorems/88e7abab-5378-47d4-b590-9d77ba2e26fe
-- title:
--   Abelian: vc stage X step
-- statement:
--   The Abelian construction uses the vc stage X step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L121-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L121-L142

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.vc_stageX_step {j : ℕ} (hj : 2 ≤ j) (hS : StageX π j W) {A₂ A₄ A₆ : 𝒪}
    (h2 : W.a₂ = π * A₂) (h4 : W.a₄ = π ^ (j + 1) * A₄) (h6 : W.a₆ = π ^ (2 * j + 1) * A₆)
    {X₁ : 𝒪} (hQ : π ∣ A₂ * X₁ ^ 2 + A₄ * X₁ + A₆) (hD : π ∣ 2 * A₂ * X₁ + A₄) :
    StageY π (j + 1) ((⟨1, π ^ j * X₁, 0, 0⟩ : VariableChange 𝒪) • W) := by sorry
