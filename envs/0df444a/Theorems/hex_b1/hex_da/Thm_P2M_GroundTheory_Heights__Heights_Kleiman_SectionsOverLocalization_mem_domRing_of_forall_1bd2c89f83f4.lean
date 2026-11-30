-- Prove2me | Theorems.hex_b1.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_domRing_of_forall_1bd2c89f83f4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_domRing_of_forall_1bd2c89f83f4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:36:55.514266+00:00
-- url     : https://prove2.me/theorems/b1dabe7e-5312-54dc-863a-e179374dc6c2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem dom Ring of forall 1bd2c89f83f4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem dom Ring of foral
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem dom Ring of forall 1bd2c89f83f4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem dom Ring of forall 1bd2c89f83f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L540-L546
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L540-L546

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
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_domRing_of_forall_1bd2c89f83f4 {i : Fin (N + 1)} {a : Ω} (h : ∀ i', x' i' ≠ 0 → a ∈ pairRing S x' x i' i) :
    a ∈ Kleiman.domRing S x x' i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_domRing_of_forall» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_domRing_of_forall_1bd2c89f83f4
