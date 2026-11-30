-- Prove2me | Theorems.hex_7e.hex_05.Thm_P2M_GroundTheory_Arith_Abelian_dvd_c__of_hasAdditiveReduction_18c601677c12
-- name    : P2M_GroundTheory_Arith_Abelian_dvd_c__of_hasAdditiveReduction_18c601677c12
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:04.776435+00:00
-- url     : https://prove2.me/theorems/7e051d22-db41-5dbc-9184-13e66859c3bb
-- title:
--   P2 M Ground Theory Arith Abelian dvd c  of has Additive Reduction 18c601677c12: P2 M Ground Theory Arith Abelian dvd c  of has Additive Reduction 18c601677c12
-- statement:
--   The P2 M Ground Theory Arith Abelian dvd c  of has Additive Reduction 18c601677c12 construction uses the P2 M Ground Theory Arith Abelian dvd c  of has Additive Reduction 18c601677c12 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L44-L47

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

theorem P2M_GroundTheory_Arith_Abelian_dvd_c__of_hasAdditiveReduction_18c601677c12
    (h : (W.map (algebraMap 𝒪 K)).HasAdditiveReduction 𝒪) : π ∣ W.c₄ := by sorry

alias «GroundTheory».«Arith».«Abelian».«dvd_c₄_of_hasAdditiveReduction» := P2M_GroundTheory_Arith_Abelian_dvd_c__of_hasAdditiveReduction_18c601677c12
