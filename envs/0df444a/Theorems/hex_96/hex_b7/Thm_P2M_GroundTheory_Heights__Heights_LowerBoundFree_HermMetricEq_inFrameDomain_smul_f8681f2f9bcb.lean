-- Prove2me | Theorems.hex_96.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_inFrameDomain_smul_f8681f2f9bcb
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_inFrameDomain_smul_f8681f2f9bcb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:41.875214+00:00
-- url     : https://prove2.me/theorems/96b76a4a-977a-578c-92f1-1aa568e0971a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq in Frame Domain smul f8681f2f9bcb: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq in Frame Domain smul f8681f2f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq in Frame Domain smul f8681f2f9bcb construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq in Frame Domain smul f8681f2f9bcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L196-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L196-L199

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_inFrameDomain_smul_f8681f2f9bcb {c : (k : K) → ι k} {f : Ω} (s : K → ℂ) (hs : ∀ k, s k ≠ 0)
    (hd : InFrameDomain y c f z) : InFrameDomain y c f (fun p => s p.1 * z p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«inFrameDomain_smul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_inFrameDomain_smul_f8681f2f9bcb
