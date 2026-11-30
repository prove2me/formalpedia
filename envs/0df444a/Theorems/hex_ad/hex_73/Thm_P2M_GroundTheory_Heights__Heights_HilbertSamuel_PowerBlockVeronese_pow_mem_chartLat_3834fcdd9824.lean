-- Prove2me | Theorems.hex_ad.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_pow_mem_chartLat_3834fcdd9824
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_pow_mem_chartLat_3834fcdd9824
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:01:00.226425+00:00
-- url     : https://prove2.me/theorems/ad73a385-b271-5380-9504-9ac4aed998f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese pow mem chart Lat 3834fcdd9824: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese pow mem chart Lat 3834fc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese pow mem chart Lat 3834fcdd9824 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese pow mem chart Lat 3834fcdd9824 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L43-L49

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_pow_mem_chartLat_3834fcdd9824 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {m : ℕ} {x : Ω} (hx : x ∈ chartLat y a m) (k : ℕ) :
    x ^ k ∈ chartLat y a (m * k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«pow_mem_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_pow_mem_chartLat_3834fcdd9824
