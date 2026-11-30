-- Prove2me | Theorems.hex_cb.hex_8e.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_IIIstar_IIstar
-- name    : GroundTheory.Arith.Abelian.kodairaNeron_bound_IIIstar_IIstar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:41:16.564923+00:00
-- url     : https://prove2.me/theorems/cb8e2c8f-76f0-5d2c-bba1-3ba91bcccae2
-- title:
--   Abelian: kodaira Neron bound IIIstar IIstar
-- statement:
--   The Abelian construction uses the kodaira Neron bound IIIstar IIstar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L214-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronStar.lean#L214-L247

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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K

theorem GroundTheory.Arith.Abelian.kodairaNeron_bound_IIIstar_IIstar (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) (h3 : π ^ 3 ∣ W.a₃) (h4 : π ^ 3 ∣ W.a₄)
    (h6 : π ^ 5 ∣ W.a₆) (hmin : ¬Scalable π W) : KNBound K W 2 := by sorry
