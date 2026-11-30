-- Prove2me | Theorems.hex_c8.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_regularAt_e39758b120d7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_regularAt_e39758b120d7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:02:50.317334+00:00
-- url     : https://prove2.me/theorems/c83ea1de-3607-5ef4-aa8b-1b9fb3ab2f2b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq eventually regular At e39758b120d7: P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq eventually regular At e39758
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq eventually regular At e39758b120d7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Herm Metric Eq eventually regular At e39758b120d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L207-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/EventuallyInFrameDomain.lean#L207-L214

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_regularAt_e39758b120d7 {m : ℕ} {γ : (Fin m → ℂ) → (Σ k, ι k) → ℂ} {w : Fin m → ℂ}
    (hγ : ContinuousAt γ w) {a : Ω} (ha : IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y a (γ w)) :
    ∀ᶠ w' in 𝓝 w, IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y a (γ w') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HermMetricEq».«eventually_regularAt» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_regularAt_e39758b120d7
