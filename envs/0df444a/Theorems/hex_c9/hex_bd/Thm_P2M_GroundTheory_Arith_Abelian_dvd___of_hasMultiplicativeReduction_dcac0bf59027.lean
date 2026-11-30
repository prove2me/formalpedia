-- Prove2me | Theorems.hex_c9.hex_bd.Thm_P2M_GroundTheory_Arith_Abelian_dvd___of_hasMultiplicativeReduction_dcac0bf59027
-- name    : P2M_GroundTheory_Arith_Abelian_dvd___of_hasMultiplicativeReduction_dcac0bf59027
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:22.885845+00:00
-- url     : https://prove2.me/theorems/c9bdf8d0-7031-5ec5-a537-3eef9cea939c
-- title:
--   P2 M Ground Theory Arith Abelian dvd   of has Multiplicative Reduction dcac0bf59027: P2 M Ground Theory Arith Abelian dvd   of has Multiplicative Reduction dcac0bf59027
-- statement:
--   The P2 M Ground Theory Arith Abelian dvd   of has Multiplicative Reduction dcac0bf59027 construction uses the P2 M Ground Theory Arith Abelian dvd   of has Multiplicative Reduction dcac0bf59027 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L49-L52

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

theorem P2M_GroundTheory_Arith_Abelian_dvd___of_hasMultiplicativeReduction_dcac0bf59027
    (h : (W.map (algebraMap 𝒪 K)).HasMultiplicativeReduction 𝒪) : π ∣ W.Δ := by sorry

alias «GroundTheory».«Arith».«Abelian».«dvd_Δ_of_hasMultiplicativeReduction» := P2M_GroundTheory_Arith_Abelian_dvd___of_hasMultiplicativeReduction_dcac0bf59027
