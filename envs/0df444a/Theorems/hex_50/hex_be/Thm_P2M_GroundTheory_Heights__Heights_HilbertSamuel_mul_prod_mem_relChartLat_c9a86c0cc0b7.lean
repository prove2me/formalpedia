-- Prove2me | Theorems.hex_50.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_prod_mem_relChartLat_c9a86c0cc0b7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_prod_mem_relChartLat_c9a86c0cc0b7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:07.436885+00:00
-- url     : https://prove2.me/theorems/50be646e-ceaf-5749-b1b0-373a56170bcf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mul prod mem rel Chart Lat c9a86c0cc0b7: P2 M Ground Theory Heights  Heights Hilbert Samuel mul prod mem rel Chart Lat c9a86c0cc0b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mul prod mem rel Chart Lat c9a86c0cc0b7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mul prod mem rel Chart Lat c9a86c0cc0b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean#L48-L64

import Mathlib
import Definitions.hex_a9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelLatticeFinite
import Definitions.hex_6a.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSecM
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
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_prod_mem_relChartLat_c9a86c0cc0b7 (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) {a a' : K → ℤ} {n : ℕ} (e : K → ℕ)
    (c0 : ∀ k, ι k) (h : ∀ k, a' k = n * a k + e k) {s : Ω} (hs : s ∈ relChartLat R y a n) :
    s * ∏ k, y ⟨k, c0 k⟩ ^ e k ∈ relChartLat R y a' 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mul_prod_mem_relChartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mul_prod_mem_relChartLat_c9a86c0cc0b7
