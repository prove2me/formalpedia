-- Prove2me | Theorems.hex_b6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_of_locGen_426cb69a9b5d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_of_locGen_426cb69a9b5d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:27.785134+00:00
-- url     : https://prove2.me/theorems/b6a016a4-6784-52e3-87b6-1cf79540f972
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Domination of loc Gen 426cb69a9b5d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Domination of lo
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Domination of loc Gen 426cb69a9b5d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Domination of loc Gen 426cb69a9b5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L215-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L215-L241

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_of_locGen_426cb69a9b5d {x : Fin (N + 1) → Ω} {x' : Fin (N' + 1) → Ω} (h : LocGen S x x') :
    Kleiman.IsDomination S x x' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isDomination_of_locGen» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isDomination_of_locGen_426cb69a9b5d
