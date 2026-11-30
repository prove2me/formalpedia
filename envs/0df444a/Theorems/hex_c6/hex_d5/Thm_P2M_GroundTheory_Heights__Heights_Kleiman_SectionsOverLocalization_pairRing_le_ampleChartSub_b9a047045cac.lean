-- Prove2me | Theorems.hex_c6.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_ampleChartSub_b9a047045cac
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_ampleChartSub_b9a047045cac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:33:59.846896+00:00
-- url     : https://prove2.me/theorems/c6d5d00e-d1f2-5c8f-af9e-4fdd6295353b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pair Ring le ample Chart Sub b9a047045cac: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pair Ring le am
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pair Ring le ample Chart Sub b9a047045cac construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pair Ring le ample Chart Sub b9a047045cac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L524-L538
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L524-L538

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_ampleChartSub_b9a047045cac {i' : Fin (N' + 1)} (hi' : x' i' ≠ 0) (i : Fin (N + 1))
    (I : Kleiman.Chart x') (hI : i' ∈ I.1) : pairRing S x' x i' i ≤ ampleChartSub x' x i I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«pairRing_le_ampleChartSub» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pairRing_le_ampleChartSub_b9a047045cac
