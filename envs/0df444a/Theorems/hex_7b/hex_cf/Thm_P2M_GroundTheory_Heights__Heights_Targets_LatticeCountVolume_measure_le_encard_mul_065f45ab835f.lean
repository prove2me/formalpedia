-- Prove2me | Theorems.hex_7b.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Targets_LatticeCountVolume_measure_le_encard_mul_065f45ab835f
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LatticeCountVolume_measure_le_encard_mul_065f45ab835f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:13.289312+00:00
-- url     : https://prove2.me/theorems/7bcfc2a7-a924-5b34-9ae9-31375cc2b9d8
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lattice Count Volume measure le encard mul 065f45ab835f: P2 M Ground Theory Heights  Heights Targets Lattice Count Volume measure le encard mul 065f45ab835f
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lattice Count Volume measure le encard mul 065f45ab835f construction uses the P2 M Ground Theory Heights  Heights Targets Lattice Count Volume measure le encard mul 065f45ab835f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLatticeCountVolume.lean#L14-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLatticeCountVolume.lean#L14-L53

import Mathlib
import Definitions.hex_20.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeCountVolume
import Definitions.hex_64.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLatticeCountVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MeasureTheory
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LatticeCountVolume

theorem P2M_GroundTheory_Heights__Heights_Targets_LatticeCountVolume_measure_le_encard_mul_065f45ab835f {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (La : Submodule ℤ E) [DiscreteTopology La] [IsZLattice ℝ La]
    (S T : Set E) (hS : MeasurableSet S) (hST : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ T) {F : Set E}
    (fund : IsAddFundamentalDomain La F μ) :
    μ S ≤ (({x : E | x ∈ La ∧ x ∈ T}.encard : ℕ∞) : ℝ≥0∞) * μ F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LatticeCountVolume».«measure_le_encard_mul» := P2M_GroundTheory_Heights__Heights_Targets_LatticeCountVolume_measure_le_encard_mul_065f45ab835f
