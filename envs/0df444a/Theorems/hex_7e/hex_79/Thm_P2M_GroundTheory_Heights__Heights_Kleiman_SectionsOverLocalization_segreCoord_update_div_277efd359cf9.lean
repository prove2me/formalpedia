-- Prove2me | Theorems.hex_7e.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_update_div_277efd359cf9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_update_div_277efd359cf9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:24.602004+00:00
-- url     : https://prove2.me/theorems/7e79277d-7135-4edb-aea1-1ba60c7489ef
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Coord update div 277efd359cf9: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Coord update di
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Coord update div 277efd359cf9 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Coord update div 277efd359cf9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SegreCoordNeZeroIff.lean#L24-L36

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_update_div_277efd359cf9 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (k : K) (i : ι k) :
    segreCoord y (Function.update c k i) / segreCoord y c = y ⟨k, i⟩ / y ⟨k, c k⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreCoord_update_div» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreCoord_update_div_277efd359cf9
