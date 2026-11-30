-- Prove2me | Theorems.hex_56.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_prod_pow_mem_chartLat_113a099839a4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_prod_pow_mem_chartLat_113a099839a4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:00:59.936886+00:00
-- url     : https://prove2.me/theorems/56fa108a-be72-5f26-b3f9-a61105cacdbd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese prod pow mem chart Lat 113a099839a4: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese prod pow mem chart
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese prod pow mem chart Lat 113a099839a4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese prod pow mem chart Lat 113a099839a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L51-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L51-L64

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_prod_pow_mem_chartLat_113a099839a4 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {T : Type} (s : Finset T) (x : T → Ω)
    (k : T → ℕ) (m : ℕ) (h : ∀ t ∈ s, k t ≠ 0 → x t ∈ chartLat y a m) :
    ∏ t ∈ s, x t ^ k t ∈ chartLat y a (m * ∑ t ∈ s, k t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«prod_pow_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_prod_pow_mem_chartLat_113a099839a4
