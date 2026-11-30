-- Prove2me | Theorems.hex_ba.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_faceSign_pair_da9c94b613b8
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_faceSign_pair_da9c94b613b8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:55.694559+00:00
-- url     : https://prove2.me/theorems/bad786ae-77a7-586c-b9be-7ed5b52e306c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum face Sign pair da9c94b613b8: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum face Sign pair da9c94
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum face Sign pair da9c94b613b8 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum face Sign pair da9c94b613b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L65-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/UpdateEraseSubset.lean#L65-L104

import Mathlib
import Definitions.hex_ae.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreMore
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KerAltSucc
import Definitions.hex_db.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisFurther
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_03.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_UpdateEraseSubset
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
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, LinearOrder (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_faceSign_pair_da9c94b613b8 (I : ∀ k, Finset (ι k)) (k₁ : K) (h2 : (I k₁).card = 2)
    (h1 : ∀ l, l ≠ k₁ → (I l).card = 1) : ∑ i ∈ I k₁, ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.faceSign I k₁ i = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«sum_faceSign_pair» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_faceSign_pair_da9c94b613b8
