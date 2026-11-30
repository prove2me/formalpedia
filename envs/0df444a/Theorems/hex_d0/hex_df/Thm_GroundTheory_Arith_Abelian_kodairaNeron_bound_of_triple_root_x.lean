-- Prove2me | Theorems.hex_d0.hex_df.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_triple_root_x
-- name    : GroundTheory.Arith.Abelian.kodairaNeron_bound_of_triple_root_x
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:47:45.65277+00:00
-- url     : https://prove2.me/theorems/d0dfb29a-92cc-5b95-8939-d3cef89c5a0f
-- title:
--   Abelian: kodaira Neron bound of triple root x
-- statement:
--   The Abelian construction uses the kodaira Neron bound of triple root x property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L309-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L309-L395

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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K

theorem GroundTheory.Arith.Abelian.kodairaNeron_bound_of_triple_root_x {j : ℕ} (hj : 2 ≤ j) (hS : StageX π j W) {A₂ A₄ A₆ : 𝒪}
    (h2 : W.a₂ = π * A₂) (h4 : W.a₄ = π ^ (j + 1) * A₄) (h6 : W.a₆ = π ^ (2 * j + 1) * A₆)
    (hD : ∀ x y X : 𝒪, W.toAffine.Equation x y → π ^ 2 ∣ x → π ∣ y → x = π ^ j * X →
      ¬π ∣ 2 * A₂ * X + A₄) :
    KNBound K W 4 := by sorry
