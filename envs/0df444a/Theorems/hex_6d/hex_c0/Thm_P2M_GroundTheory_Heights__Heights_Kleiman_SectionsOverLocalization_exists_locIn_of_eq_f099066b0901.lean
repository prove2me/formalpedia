-- Prove2me | Theorems.hex_6d.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_locIn_of_eq_f099066b0901
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_locIn_of_eq_f099066b0901
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:48.545651+00:00
-- url     : https://prove2.me/theorems/6dc06626-5e38-5f1f-948d-807dcdd2994e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists loc In of eq f099066b0901: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists loc In of eq f099
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists loc In of eq f099066b0901 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists loc In of eq f099066b0901 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockComp.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockComp.lean#L19-L22

import Mathlib
import Definitions.hex_15.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastExtra
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_38.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneMemSecOverZero
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e6.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosed
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
import Definitions.hex_5f.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_locIn_of_eq_f099066b0901 {A B : Subalgebra F Ω} (hAB : A = B) (p : Ideal A) (hp : p.IsPrime) :
    ∃ q : Ideal B, q.IsPrime ∧ IndefiniteRowSideFullHecke.Kleiman2.locIn A p = IndefiniteRowSideFullHecke.Kleiman2.locIn B q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_locIn_of_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_locIn_of_eq_f099066b0901
