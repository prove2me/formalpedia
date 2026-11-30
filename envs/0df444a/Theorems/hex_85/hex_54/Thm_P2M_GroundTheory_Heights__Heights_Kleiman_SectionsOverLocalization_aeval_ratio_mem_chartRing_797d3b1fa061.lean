-- Prove2me | Theorems.hex_85.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_ratio_mem_chartRing_797d3b1fa061
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_ratio_mem_chartRing_797d3b1fa061
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:46.087381+00:00
-- url     : https://prove2.me/theorems/8554515c-b2bb-5714-b530-52505183c8e1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval ratio mem chart Ring 797d3b1fa061: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval ratio mem c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval ratio mem chart Ring 797d3b1fa061 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval ratio mem chart Ring 797d3b1fa061 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L42-L47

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
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_ratio_mem_chartRing_797d3b1fa061 (i : Fin (N + 1)) (p : Kleiman.Poly S N) :
    aeval (fun j => baseVec y k₀ e j / baseVec y k₀ e i) p ∈
      ReciprocityTheory.ChartRestriction.G.Geo.chartRing S (baseVec y k₀ e) i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«aeval_ratio_mem_chartRing» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_ratio_mem_chartRing_797d3b1fa061
