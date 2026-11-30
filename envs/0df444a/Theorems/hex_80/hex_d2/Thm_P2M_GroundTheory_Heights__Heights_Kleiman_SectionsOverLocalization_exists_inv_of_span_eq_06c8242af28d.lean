-- Prove2me | Theorems.hex_80.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_span_eq_06c8242af28d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_span_eq_06c8242af28d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:41.893297+00:00
-- url     : https://prove2.me/theorems/80d21ef2-9390-5f83-90ac-92d9bb96b4e9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists inv of span eq 06c8242af28d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists inv of span eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists inv of span eq 06c8242af28d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists inv of span eq 06c8242af28d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L229-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L229-L237

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_span_eq_06c8242af28d (Q : Kleiman.LineBundle S x) {m : ℕ} (h : Fin m → Ω)
    {i : Fin (N + 1)} (hi : x i ≠ 0)
    (hgen : Submodule.span (Kleiman.chartRing S x (Kleiman.singleChart hi)) (Set.range h) =
      Q.sub (Kleiman.singleChart hi)) :
    ∃ w : Fin m → Ω, (∀ a b, h a * w b ∈ Kleiman.chartRing S x (Kleiman.singleChart hi)) ∧
      ∑ b, h b * w b = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_inv_of_span_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_inv_of_span_eq_06c8242af28d
