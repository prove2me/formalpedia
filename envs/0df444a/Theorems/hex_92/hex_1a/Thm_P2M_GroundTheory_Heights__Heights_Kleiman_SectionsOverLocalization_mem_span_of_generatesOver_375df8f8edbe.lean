-- Prove2me | Theorems.hex_92.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_375df8f8edbe
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_375df8f8edbe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:36:58.759013+00:00
-- url     : https://prove2.me/theorems/921ae753-b1fd-548c-a78d-8a9c7802d5f5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of generates Over 375df8f8edbe: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of gener
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of generates Over 375df8f8edbe construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of generates Over 375df8f8edbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L465-L517
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L465-L517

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_375df8f8edbe (Q : Kleiman.LineBundle S x) (n : ℤ) {m : ℕ} (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) {n' : ℕ} (x' : Fin n' → Ω)
    (hgo : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.GeneratesOver S (graphVec x s) (graphDeg n) x')
    {i : Fin (N + 1)} (hi : x i ≠ 0) {t : Ω} (ht : t ∈ Q.sub (Kleiman.singleChart hi)) :
    t ∈ Submodule.span (Kleiman.chartRing S x (Kleiman.singleChart hi)) (Set.range x') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_span_of_generatesOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_generatesOver_375df8f8edbe
