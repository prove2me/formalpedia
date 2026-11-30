-- Prove2me | Theorems.hex_c3.hex_53.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_zero_86511d438cd3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_zero_86511d438cd3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:08.522373+00:00
-- url     : https://prove2.me/theorems/c3531fc4-7cd4-4e1b-929c-616e27faa5a0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog zero 86511d438cd3: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog zero 86511d438cd3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog zero 86511d438cd3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog zero 86511d438cd3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L22-L22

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_zero_86511d438cd3 (a : K → ℕ) : IsMultiHomog (0 : MRing ι) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«homog_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_zero_86511d438cd3
