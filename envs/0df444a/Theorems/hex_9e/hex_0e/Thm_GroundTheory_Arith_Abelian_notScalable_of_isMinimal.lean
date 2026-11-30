-- Prove2me | Theorems.hex_9e.hex_0e.Thm_GroundTheory_Arith_Abelian_notScalable_of_isMinimal
-- name    : GroundTheory.Arith.Abelian.notScalable_of_isMinimal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:01:49.705247+00:00
-- url     : https://prove2.me/theorems/9e0eef2d-0706-5232-b3b9-af4b70939921
-- title:
--   Abelian: not Scalable of is Minimal
-- statement:
--   The Abelian construction uses the not Scalable of is Minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L88-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L88-L135

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ

theorem GroundTheory.Arith.Abelian.notScalable_of_isMinimal [h : IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))] (hΔ : W.Δ ≠ 0) :
    ∀ C : VariableChange 𝒪, ¬Scalable π (C • W) := by sorry
