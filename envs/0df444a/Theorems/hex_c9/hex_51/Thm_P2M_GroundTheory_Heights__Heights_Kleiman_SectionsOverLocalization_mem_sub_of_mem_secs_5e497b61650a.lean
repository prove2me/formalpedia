-- Prove2me | Theorems.hex_c9.hex_51.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_of_mem_secs_5e497b61650a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_of_mem_secs_5e497b61650a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:44.247351+00:00
-- url     : https://prove2.me/theorems/c95140cb-a7f9-598c-80e5-38348948f7fb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sub of mem secs 5e497b61650a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sub of mem secs 5e49
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sub of mem secs 5e497b61650a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sub of mem secs 5e497b61650a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L461-L463
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L461-L463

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_of_mem_secs_5e497b61650a {F : Kleiman.SubSystem S x Ω} {t : Ω} (ht : t ∈ F.secs) (I : Kleiman.Chart x) :
    t ∈ F.sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_sub_of_mem_secs» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_of_mem_secs_5e497b61650a
