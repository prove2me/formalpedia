-- Prove2me | Theorems.hex_b6.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_ne_zero_iff_18204be8cc08
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_ne_zero_iff_18204be8cc08
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:27:37.246725+00:00
-- url     : https://prove2.me/theorems/b685ccc3-51d2-5c10-ac5d-91edb02318a5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Coord ne zero iff 18204be8cc08: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Coord ne zero
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Coord ne zero iff 18204be8cc08 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Coord ne zero iff 18204be8cc08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean#L18-L22

import Mathlib
import Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
import Definitions.hex_86.hex_70.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_DominationDegreeFormOfReading
import Definitions.hex_c2.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreCoordNeZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_ne_zero_iff_18204be8cc08 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) :
    segreCoord y c ≠ 0 ↔ ∀ k, y ⟨k, c k⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreCoord_ne_zero_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_ne_zero_iff_18204be8cc08
