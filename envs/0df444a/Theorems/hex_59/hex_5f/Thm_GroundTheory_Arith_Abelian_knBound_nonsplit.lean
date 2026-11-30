-- Prove2me | Theorems.hex_59.hex_5f.Thm_GroundTheory_Arith_Abelian_knBound_nonsplit
-- name    : GroundTheory.Arith.Abelian.knBound_nonsplit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:01:49.728508+00:00
-- url     : https://prove2.me/theorems/595f3894-74fb-5c71-8374-554a61836258
-- title:
--   Abelian: kn Bound nonsplit
-- statement:
--   The Abelian construction uses the kn Bound nonsplit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L201-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L201-L227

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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ

theorem GroundTheory.Arith.Abelian.knBound_nonsplit [IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))]
    (hm : (W.map (algebraMap 𝒪 K)).HasMultiplicativeReduction 𝒪)
    (hns : ¬(W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪) : KNBound K W 2 := by sorry
