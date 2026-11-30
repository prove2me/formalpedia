-- Prove2me | Theorems.hex_c5.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_finsum_nonpos_of_f839c427448f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_finsum_nonpos_of_f839c427448f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:22:38.492608+00:00
-- url     : https://prove2.me/theorems/c5de811c-70ac-590c-8a79-0b48c232a846
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive finsum nonpos of f839c427448f: P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive finsum nonpos o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive finsum nonpos of f839c427448f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Integral Against Positive finsum nonpos of f839c427448f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralAgainstPositive.lean#L19-L22

import Mathlib
import Definitions.hex_9b.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntegralAgainstPositive
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntegralAgainstPositive
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_finsum_nonpos_of_f839c427448f {α : Sort*} {f : α → ℝ} (h : ∀ x, f x ≤ 0) : ∑ᶠ x, f x ≤ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«IntegralAgainstPositive».«finsum_nonpos_of» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_finsum_nonpos_of_f839c427448f
