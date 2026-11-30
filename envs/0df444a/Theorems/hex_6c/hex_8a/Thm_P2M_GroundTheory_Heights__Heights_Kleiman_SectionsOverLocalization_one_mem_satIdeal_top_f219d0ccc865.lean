-- Prove2me | Theorems.hex_6c.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_one_mem_satIdeal_top_f219d0ccc865
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_one_mem_satIdeal_top_f219d0ccc865
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:25:55.927881+00:00
-- url     : https://prove2.me/theorems/6c8aafd0-ba8e-52e6-995b-dc69449c0d88
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization one mem sat Ideal top f219d0ccc865: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization one mem sat Ideal top
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization one mem sat Ideal top f219d0ccc865 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization one mem sat Ideal top f219d0ccc865 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L88-L92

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_one_mem_satIdeal_top_f219d0ccc865 : (1 : Kleiman.Poly S N) ∈ satIdeal S y k₀ e (⊤ : Ideal (MRingOver S ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«one_mem_satIdeal_top» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_one_mem_satIdeal_top_f219d0ccc865
