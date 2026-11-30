-- Prove2me | Theorems.hex_d2.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_joinRing_7bcd3fd5bcbe
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_joinRing_7bcd3fd5bcbe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:33.35102+00:00
-- url     : https://prove2.me/theorems/d22fcccb-14bb-5d1b-991e-10ba6b5478c1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring le join Ring 7bcd3fd5bcbe: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring le join R
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring le join Ring 7bcd3fd5bcbe construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Ring le join Ring 7bcd3fd5bcbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L418-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L418-L421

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_joinRing_7bcd3fd5bcbe (s : Fin m → Ω) (i' : Fin (N' + 1)) {i : Fin (N + 1)} (hi : x i ≠ 0) (j : Fin m) :
    graphRing S x s i j ≤ joinRing S x' x s i' i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«graphRing_le_joinRing» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_le_joinRing_7bcd3fd5bcbe
