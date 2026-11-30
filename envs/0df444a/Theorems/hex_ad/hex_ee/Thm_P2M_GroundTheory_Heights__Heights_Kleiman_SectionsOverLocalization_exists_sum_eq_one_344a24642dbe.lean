-- Prove2me | Theorems.hex_ad.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_344a24642dbe
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_344a24642dbe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:54.962019+00:00
-- url     : https://prove2.me/theorems/adee75fa-bba4-52db-8d38-9a30e231fb9c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists sum eq one 344a24642dbe: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists sum eq one 344a2464
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists sum eq one 344a24642dbe construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists sum eq one 344a24642dbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L78-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L78-L104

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_344a24642dbe {A : Subalgebra S Ω} {m : ℕ} (g : Fin m → Ω) (Q' : Submodule A Ω)
    (hQQ : Submodule.span A (Set.range g) * Q' = 1) :
    ∃ w : Fin m → Ω, (∀ b, w b ∈ Q') ∧ (∀ a b, g a * w b ∈ A) ∧ ∑ b, g b * w b = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_sum_eq_one» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_sum_eq_one_344a24642dbe
