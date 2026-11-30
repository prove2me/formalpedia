-- Prove2me | Theorems.hex_6b.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_eq_zero_of_mem_dehom_mIdealOver_f9cc0e1e299b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_eq_zero_of_mem_dehom_mIdealOver_f9cc0e1e299b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:53.49639+00:00
-- url     : https://prove2.me/theorems/6b69d7a6-cdc7-58c6-8957-0e1fcc0e1443
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization eq zero of mem dehom m Ideal Over f9cc0e1e299b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization eq zero of
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization eq zero of mem dehom m Ideal Over f9cc0e1e299b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization eq zero of mem dehom m Ideal Over f9cc0e1e299b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L113-L116

import Mathlib
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalEqZeroOfMemSatIdealModel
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver mIdealOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
  {J : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_eq_zero_of_mem_dehom_mIdealOver_f9cc0e1e299b {d : ∀ k, ι k} {u : Ω} (hu : u ∈ dehom S y (mIdealOver S y) d) :
    u = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«eq_zero_of_mem_dehom_mIdealOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_eq_zero_of_mem_dehom_mIdealOver_f9cc0e1e299b
