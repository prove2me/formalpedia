-- Prove2me | Theorems.hex_6b.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_charZero_of_isArithVar_9b85c159228d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_charZero_of_isArithVar_9b85c159228d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:30:05.592192+00:00
-- url     : https://prove2.me/theorems/6b9e96a5-6ea0-5736-91a6-498bb3f08d9b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Upper Normalisation char Zero of is Arith Var 9b85c159228d: P2 M Ground Theory Heights  Heights Hilbert Samuel Upper Normalisation char Zero of is Ar
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Upper Normalisation char Zero of is Arith Var 9b85c159228d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Upper Normalisation char Zero of is Arith Var 9b85c159228d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PUpperNormalisation.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PUpperNormalisation.lean#L18-L28

import Mathlib
import Definitions.hex_ef.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUpperNormalisation
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.UpperNormalisation
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_charZero_of_isArithVar_9b85c159228d {y : (Σ k, ι k) → Ω} {d : ℕ} (h : IsArithVar (mCoordIdeal y) d) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«UpperNormalisation».«charZero_of_isArithVar» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_UpperNormalisation_charZero_of_isArithVar_9b85c159228d
