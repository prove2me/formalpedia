-- Prove2me | Theorems.hex_82.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_conj_f2e9458579b3
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_conj_f2e9458579b3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:02:59.653394+00:00
-- url     : https://prove2.me/theorems/82fd1433-1852-5b0a-8cfa-d3ce06e83441
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Loc Section conj f2e9458579b3: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Loc Section conj f2e9458579
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Loc Section conj f2e9458579b3 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq is Loc Section conj f2e9458579b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L169-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L169-L173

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_conj_f2e9458579b3 {W : ChartBundle ℤ (segreCoord y) N E} {e : E}
    (he : IndefiniteRowSideFullHecke.LowerBoundFree.IsLocSection y W z e) :
    IndefiniteRowSideFullHecke.LowerBoundFree.IsLocSection y W (fun p => starRingEnd ℂ (z p)) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«isLocSection_conj» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_conj_f2e9458579b3
