-- Prove2me | Theorems.hex_d8.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_joinRing_98fb0740cae5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_joinRing_98fb0740cae5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:55.037365+00:00
-- url     : https://prove2.me/theorems/d8237c4c-6172-5a57-869f-73c9ce404d15
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pair Ring le join Ring 98fb0740cae5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pair Ring le join Rin
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pair Ring le join Ring 98fb0740cae5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pair Ring le join Ring 98fb0740cae5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L397-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L397-L402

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_joinRing_98fb0740cae5 (s : Fin m → Ω) (i' : Fin (N' + 1)) (i : Fin (N + 1)) (j : Fin m) :
    pairRing S x' x i' i ≤ joinRing S x' x s i' i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«pairRing_le_joinRing» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_joinRing_98fb0740cae5
