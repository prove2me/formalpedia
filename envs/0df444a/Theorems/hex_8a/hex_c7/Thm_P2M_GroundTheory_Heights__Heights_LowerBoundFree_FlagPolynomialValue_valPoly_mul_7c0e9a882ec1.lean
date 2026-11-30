-- Prove2me | Theorems.hex_8a.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_mul_7c0e9a882ec1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_mul_7c0e9a882ec1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:51:23.931214+00:00
-- url     : https://prove2.me/theorems/8ac7c8c9-60a7-54b1-9265-d3a7c158db1f
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value val Poly mul 7c0e9a882ec1: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value val Poly mul 7c0e9a882e
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value val Poly mul 7c0e9a882ec1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value val Poly mul 7c0e9a882ec1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagPolyValue.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagPolyValue.lean#L38-L43

import Mathlib
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_dd.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagPolyValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_mul_7c0e9a882ec1 {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} {σ : Type} {P P' : MvPolynomial σ Ω}
    {Q Q' : MvPolynomial σ ℂ} (h : ValPoly y z P Q) (h' : ValPoly y z P' Q') :
    ValPoly y z (P * P') (Q * Q') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagPolynomialValue».«valPoly_mul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_valPoly_mul_7c0e9a882ec1
