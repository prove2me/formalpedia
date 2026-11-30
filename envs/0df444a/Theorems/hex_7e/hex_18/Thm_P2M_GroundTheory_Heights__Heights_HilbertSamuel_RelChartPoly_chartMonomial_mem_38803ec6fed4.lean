-- Prove2me | Theorems.hex_7e.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_chartMonomial_mem_38803ec6fed4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_chartMonomial_mem_38803ec6fed4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:45:25.580051+00:00
-- url     : https://prove2.me/theorems/7e18e637-407d-4ab3-a485-72706fbb66fb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly chart Monomial mem 38803ec6fed4: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly chart Monomial mem 38803ec6fed4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly chart Monomial mem 38803ec6fed4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly chart Monomial mem 38803ec6fed4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelChartPoly.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelChartPoly.lean#L15-L23

import Mathlib
import Definitions.hex_4a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelChartPoly
import Definitions.hex_94.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelChartPoly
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelChartPoly
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_chartMonomial_mem_38803ec6fed4 (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (e : K → ℕ) :
    ∏ k, y ⟨k, c k⟩ ^ e k ∈ relSecM R y e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelChartPoly».«chartMonomial_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_chartMonomial_mem_38803ec6fed4
