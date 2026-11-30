-- Prove2me | Theorems.hex_bf.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_proof_1c1527002c1f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_proof_1c1527002c1f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:23:49.421047+00:00
-- url     : https://prove2.me/theorems/bf41afb0-4031-4b58-8d1d-ae2e775f35fc
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value proof 1c1527002c1f: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value proof 1c1527002c1f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value proof 1c1527002c1f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value proof 1c1527002c1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagPolyValue.lean#L53-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagPolyValue.lean#L53-L63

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_proof_1c1527002c1f : FlagPolynomialValue.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagPolynomialValue».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_proof_1c1527002c1f
