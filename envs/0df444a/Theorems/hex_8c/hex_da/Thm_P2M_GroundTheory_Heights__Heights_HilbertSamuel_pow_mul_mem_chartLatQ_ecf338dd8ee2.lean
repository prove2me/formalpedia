-- Prove2me | Theorems.hex_8c.hex_da.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_mul_mem_chartLatQ_ecf338dd8ee2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_mul_mem_chartLatQ_ecf338dd8ee2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:12.069745+00:00
-- url     : https://prove2.me/theorems/8cdaab74-9cf8-549c-b11f-e2c48fe74ad0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel pow mul mem chart Lat Q ecf338dd8ee2: P2 M Ground Theory Heights  Heights Hilbert Samuel pow mul mem chart Lat Q ecf338dd8ee2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel pow mul mem chart Lat Q ecf338dd8ee2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel pow mul mem chart Lat Q ecf338dd8ee2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftSectionBound.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PShiftSectionBound.lean#L31-L42

import Mathlib
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_49.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftQuotientBound
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_0e.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftSectionBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
  {y : (Σ k, ι k) → Ω}
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_mul_mem_chartLatQ_ecf338dd8ee2 (c : ∀ k, ι k) (b : K → ℤ) {s : Ω} (hs : s ∈ chartLatQ y b 1) (j : ℕ) :
    (∏ k, y ⟨k, c k⟩) ^ j * s ∈ chartLatQ y (b + fun _ => (j : ℤ)) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«pow_mul_mem_chartLatQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_pow_mul_mem_chartLatQ_ecf338dd8ee2
