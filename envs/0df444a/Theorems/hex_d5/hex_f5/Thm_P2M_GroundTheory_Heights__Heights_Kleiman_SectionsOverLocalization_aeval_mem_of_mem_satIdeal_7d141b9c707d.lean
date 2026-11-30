-- Prove2me | Theorems.hex_d5.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mem_of_mem_satIdeal_7d141b9c707d
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mem_of_mem_satIdeal_7d141b9c707d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:34:24.882125+00:00
-- url     : https://prove2.me/theorems/d5f53d32-e71f-50e7-a829-5b46ce63325f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval mem of mem sat Ideal 7d141b9c707d: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval mem of mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval mem of mem sat Ideal 7d141b9c707d construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval mem of mem sat Ideal 7d141b9c707d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L49-L64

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mem_of_mem_satIdeal_7d141b9c707d [DecidableEq K] {p : Kleiman.Poly S N} (hp : p ∈ satIdeal S y k₀ e J) {i : Fin (N + 1)}
    (hi : baseVec y k₀ e i ≠ 0) {d : ∀ k, ι k} (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) :
    aeval (fun j => baseVec y k₀ e j / baseVec y k₀ e i) p ∈
      Submodule.span (overRing (S := S) y k₀ e d i) (dehom S y J d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«aeval_mem_of_mem_satIdeal» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mem_of_mem_satIdeal_7d141b9c707d
