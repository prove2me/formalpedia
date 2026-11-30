-- Prove2me | Theorems.hex_ce.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_sum_chart_9d2c45c31ea4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_sum_chart_9d2c45c31ea4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:16:21.060669+00:00
-- url     : https://prove2.me/theorems/ce9f954b-74a2-5a59-b077-079a86fab308
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound sum chart 9d2c45c31ea4: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound sum chart 9d2c45c31ea4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound sum chart 9d2c45c31ea4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Torsion Bound sum chart 9d2c45c31ea4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelTorsionBound.lean#L65-L67

import Mathlib
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_d9.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelTorsionBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelTorsionBound
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
omit [Fintype K] [DecidableEq K]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_sum_chart_9d2c45c31ea4 (c : ∀ k, ι k) (N : ℕ) (k : K) : ∑ i, (if c k = i then N else 0) = N := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelTorsionBound».«sum_chart» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelTorsionBound_sum_chart_9d2c45c31ea4
