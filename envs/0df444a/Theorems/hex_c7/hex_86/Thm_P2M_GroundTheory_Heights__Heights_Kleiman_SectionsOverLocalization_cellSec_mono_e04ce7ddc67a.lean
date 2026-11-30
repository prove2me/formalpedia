-- Prove2me | Theorems.hex_c7.hex_86.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellSec_mono_e04ce7ddc67a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellSec_mono_e04ce7ddc67a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:32:36.236205+00:00
-- url     : https://prove2.me/theorems/c7860833-ca71-54f5-923c-c1728dcf8302
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Sec mono e04ce7ddc67a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Sec mono e04ce7ddc67a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Sec mono e04ce7ddc67a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cell Sec mono e04ce7ddc67a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsBaseCell.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CellMeetsBaseCell.lean#L12-L24

import Mathlib
import Definitions.hex_61.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreLast
import Definitions.hex_0d.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerBis
import Definitions.hex_79.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraBis
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_2b.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellMeetsBaseCell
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
variable {S : Type} [CommRing S] {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellSec_mono_e04ce7ddc67a [∀ k, Fintype (ι k)] (y : (Σ k, ι k) → Ω) (γ : K → ℤ) {I I' : ∀ k, Finset (ι k)} (h : ∀ k, I k ⊆ I' k)
    (hI' : CellMeets y I') : cellSec S y γ I ≤ cellSec S y γ I' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«cellSec_mono» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cellSec_mono_e04ce7ddc67a
