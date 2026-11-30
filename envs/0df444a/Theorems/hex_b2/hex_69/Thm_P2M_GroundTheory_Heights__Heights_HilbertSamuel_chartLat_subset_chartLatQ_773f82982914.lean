-- Prove2me | Theorems.hex_b2.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_subset_chartLatQ_773f82982914
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_subset_chartLatQ_773f82982914
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:27:17.52234+00:00
-- url     : https://prove2.me/theorems/b269aa19-1462-5140-bfad-f98608115e56
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat subset chart Lat Q 773f82982914: P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat subset chart Lat Q 773f82982914
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat subset chart Lat Q 773f82982914 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat subset chart Lat Q 773f82982914 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatRank.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatRank.lean#L10-L16

import Mathlib
import Definitions.hex_d6.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatRank
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_9e.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatRank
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_subset_chartLatQ_773f82982914 {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ) (n : ℕ) {s : Ω} (hs : s ∈ chartLat y a n) :
    s ∈ chartLatQ y a n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«chartLat_subset_chartLatQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_subset_chartLatQ_773f82982914
