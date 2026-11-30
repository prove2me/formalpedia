-- Prove2me | Theorems.hex_57.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_dominates_577e9bf21e11
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_dominates_577e9bf21e11
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:18.93673+00:00
-- url     : https://prove2.me/theorems/578abc02-49b6-45f0-bcd4-ded007284eeb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc Gen of dominates 577e9bf21e11: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc Gen of dominates 57
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc Gen of dominates 577e9bf21e11 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization loc Gen of dominates 577e9bf21e11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L243-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L243-L253

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_dominates_577e9bf21e11 {x : Fin (N + 1) → Ω} {x' : Fin (N' + 1) → Ω}
    (h : IndefiniteRowSideFullHecke.Kleiman2.Dominates S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) : LocGen S x x' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«locGen_of_dominates» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locGen_of_dominates_577e9bf21e11
