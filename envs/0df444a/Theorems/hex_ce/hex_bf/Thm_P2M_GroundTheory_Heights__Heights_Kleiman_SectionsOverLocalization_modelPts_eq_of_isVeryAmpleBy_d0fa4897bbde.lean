-- Prove2me | Theorems.hex_ce.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_eq_of_isVeryAmpleBy_d0fa4897bbde
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_eq_of_isVeryAmpleBy_d0fa4897bbde
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:01.515171+00:00
-- url     : https://prove2.me/theorems/cebf2059-5120-58f8-bc7c-ee7a323c5a90
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts eq of is Very Ample By d0fa4897bbde: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts eq of is Very Ample By d0fa4897bbde construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization model Pts eq of is Very Ample By d0fa4897bbde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L394-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L394-L406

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_eq_of_isVeryAmpleBy_d0fa4897bbde (Q : Kleiman.LineBundle S x) {r : ℕ} {h : Fin (r + 1) → Ω}
    (hva : Kleiman.IsVeryAmpleBy Q.toSubSystem h) :
    IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) = IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«modelPts_eq_of_isVeryAmpleBy» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_eq_of_isVeryAmpleBy_d0fa4897bbde
