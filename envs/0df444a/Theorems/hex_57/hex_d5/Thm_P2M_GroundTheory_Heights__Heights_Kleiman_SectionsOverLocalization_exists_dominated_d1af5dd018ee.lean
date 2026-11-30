-- Prove2me | Theorems.hex_57.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_dominated_d1af5dd018ee
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_dominated_d1af5dd018ee
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:30.454595+00:00
-- url     : https://prove2.me/theorems/57d589f9-9e2c-579f-8fb5-ccd1539a7742
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists dominated d1af5dd018ee: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists dominated d1af5dd018
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists dominated d1af5dd018ee construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists dominated d1af5dd018ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L267-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L267-L345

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_dominated_d1af5dd018ee (B A : Subalgebra S Ω) (p : Ideal B) [hp : p.IsPrime] (hAZ : A ≤ fracSub B p) :
    ∃ q : Ideal A, q.IsPrime ∧ IndefiniteRowSideFullHecke.Kleiman2.locIn A q ≤ IndefiniteRowSideFullHecke.Kleiman2.locIn B p ∧
      ∀ a ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A q, a⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn B p → a⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_dominated» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_dominated_d1af5dd018ee
