-- Prove2me | Theorems.hex_87.hex_9d.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_double_root_y
-- name    : GroundTheory.Arith.Abelian.kodairaNeron_bound_of_double_root_y
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:47:48.782103+00:00
-- url     : https://prove2.me/theorems/879d3948-5607-5d84-bdfb-805759bfaf3e
-- title:
--   Abelian: kodaira Neron bound of double root y
-- statement:
--   The Abelian construction uses the kodaira Neron bound of double root y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L226-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L226-L307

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

theorem GroundTheory.Arith.Abelian.kodairaNeron_bound_of_double_root_y {j : ℕ} (hj : 2 ≤ j) (hS : StageY π j W) {A₃ A₆ : 𝒪}
    (h3 : W.a₃ = π ^ j * A₃) (h6 : W.a₆ = π ^ (2 * j) * A₆)
    (hD : ∀ x y Y : 𝒪, W.toAffine.Equation x y → π ^ 2 ∣ x → y = π ^ j * Y →
      ¬π ∣ 2 * Y + A₃) :
    KNBound K W 4 := by sorry
