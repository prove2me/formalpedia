-- Prove2me | Theorems.hex_53.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_one_matrix_b03f818db375
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_one_matrix_b03f818db375
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:01:49.323817+00:00
-- url     : https://prove2.me/theorems/53d74c28-cc50-54f1-b711-fc8c6850c211
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Value At one matrix b03f818db375: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Value At one matrix b03f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Value At one matrix b03f818db375 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Value At one matrix b03f818db375 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L140-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L140-L145

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_one_matrix_b03f818db375 (p q : Fin N) :
    IndefiniteRowSideFullHecke.LowerBoundFree.IsValueAt y ((1 : Matrix (Fin N) (Fin N) Ω) p q) z
      ((1 : Matrix (Fin N) (Fin N) ℂ) p q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«isValueAt_one_matrix» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isValueAt_one_matrix_b03f818db375
