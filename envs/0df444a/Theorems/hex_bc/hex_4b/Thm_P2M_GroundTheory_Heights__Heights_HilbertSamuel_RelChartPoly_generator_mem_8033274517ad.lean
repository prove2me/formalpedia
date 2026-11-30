-- Prove2me | Theorems.hex_bc.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_generator_mem_8033274517ad
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_generator_mem_8033274517ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:24:21.404372+00:00
-- url     : https://prove2.me/theorems/bc4b9d32-e06b-5c77-b777-144f6ac3115a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly generator mem 8033274517ad: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly generator mem 8033274517ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly generator mem 8033274517ad construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel Chart Poly generator mem 8033274517ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelChartPoly.lean#L35-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelChartPoly.lean#L35-L63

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_generator_mem_8033274517ad (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (p : Σ k, ι k) :
    y p / y ⟨p.1, c p.1⟩ * ∏ k, y ⟨k, c k⟩ ∈ relSecM R y (fun _ => 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelChartPoly».«generator_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelChartPoly_generator_mem_8033274517ad
