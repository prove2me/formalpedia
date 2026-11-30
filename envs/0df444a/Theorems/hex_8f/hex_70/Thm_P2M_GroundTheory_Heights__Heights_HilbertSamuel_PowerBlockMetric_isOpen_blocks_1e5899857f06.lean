-- Prove2me | Theorems.hex_8f.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_isOpen_blocks_1e5899857f06
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_isOpen_blocks_1e5899857f06
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:02.559169+00:00
-- url     : https://prove2.me/theorems/8f7023aa-adab-5b74-bfd7-f374f7e18626
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric is Open blocks 1e5899857f06: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric is Open blocks 1e5899857f06
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric is Open blocks 1e5899857f06 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric is Open blocks 1e5899857f06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L467-L474
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L467-L474

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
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
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_isOpen_blocks_1e5899857f06 {K : Type} [Fintype K] {ι : K → Type} :
    IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«isOpen_blocks» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_isOpen_blocks_1e5899857f06
