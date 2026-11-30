-- Prove2me | Theorems.hex_ca.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_eventually_shift_le_908ca906a074
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_eventually_shift_le_908ca906a074
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:21:18.04286+00:00
-- url     : https://prove2.me/theorems/ca8fee7a-d98c-5457-981e-4902f9fe5c5a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections eventually shift le 908ca906a074: P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections eventually shift le 908ca9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections eventually shift le 908ca906a074 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Euclidean Sections eventually shift le 908ca906a074 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEuclideanSections.lean#L43-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PEuclideanSections.lean#L43-L95

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_9c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSectionsPower
import Definitions.hex_93.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionsNonzero
import Definitions.hex_b0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegree
import Definitions.hex_b5.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEuclideanSections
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.EuclideanSections
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_eventually_shift_le_908ca906a074 (D m : ℕ) (b E δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N → N ≤ n + m →
      b * ((N : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) + E * ((N : ℝ) + 1) ^ D ≤
        (b + δ) * ((n : ℝ) ^ (D + 1) / ((D + 1).factorial : ℝ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«EuclideanSections».«eventually_shift_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_EuclideanSections_eventually_shift_le_908ca906a074
