-- Prove2me | Theorems.hex_b5.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_segreCoord_6830fdd503b6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_segreCoord_6830fdd503b6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:57.052203+00:00
-- url     : https://prove2.me/theorems/b5940bb9-a4c3-5432-b3e4-b6e41d52aba9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model segre Coord 6830fdd503b6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model segre Coor
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model segre Coord 6830fdd503b6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization same Model segre Coord 6830fdd503b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean#L58-L65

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
variable (R : Type) [CommRing R] [Algebra R Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_segreCoord_6830fdd503b6 (y : (Σ k, ι k) → Ω) :
    IndefiniteRowSideFullHecke.Kleiman2.SameModel R y (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (segreCoord y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«sameModel_segreCoord» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sameModel_segreCoord_6830fdd503b6
