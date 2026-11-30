-- Prove2me | Theorems.hex_cc.hex_69.Thm_P2M_GroundTheory_Arith_Abelian___ne_zero_of_isElliptic_2fbdf3b1f9c1
-- name    : P2M_GroundTheory_Arith_Abelian___ne_zero_of_isElliptic_2fbdf3b1f9c1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:00:21.543231+00:00
-- url     : https://prove2.me/theorems/cc69a718-cf19-512b-943b-5205e651aadf
-- title:
--   P2 M Ground Theory Arith Abelian   ne zero of is Elliptic 2fbdf3b1f9c1: P2 M Ground Theory Arith Abelian   ne zero of is Elliptic 2fbdf3b1f9c1
-- statement:
--   The P2 M Ground Theory Arith Abelian   ne zero of is Elliptic 2fbdf3b1f9c1 construction uses the P2 M Ground Theory Arith Abelian   ne zero of is Elliptic 2fbdf3b1f9c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L139-L144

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

theorem P2M_GroundTheory_Arith_Abelian___ne_zero_of_isElliptic_2fbdf3b1f9c1 {𝒪 : Type*} [CommRing 𝒪] (K : Type*) [Field K] [Algebra 𝒪 K]
    (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] : W.Δ ≠ 0 := by sorry

alias «GroundTheory».«Arith».«Abelian».«Δ_ne_zero_of_isElliptic» := P2M_GroundTheory_Arith_Abelian___ne_zero_of_isElliptic_2fbdf3b1f9c1
