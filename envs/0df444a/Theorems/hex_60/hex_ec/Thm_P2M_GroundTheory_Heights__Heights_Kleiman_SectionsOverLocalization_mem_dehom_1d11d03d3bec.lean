-- Prove2me | Theorems.hex_60.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_dehom_1d11d03d3bec
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_dehom_1d11d03d3bec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:23:35.602501+00:00
-- url     : https://prove2.me/theorems/60eceec1-2b33-5c74-a002-f344dc848cc9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem dehom 1d11d03d3bec: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem dehom 1d11d03d3bec
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem dehom 1d11d03d3bec construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem dehom 1d11d03d3bec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L36-L38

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_dehom_1d11d03d3bec {g : MRingOver S ι} {a : K → ℕ} (hg : g ∈ J) (ha : IsMultiHomog g a) (d : ∀ k, ι k) :
    aeval y g * ∏ k, y ⟨k, d k⟩ ^ (-(a k : ℤ)) ∈ dehom S y J d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_dehom» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_dehom_1d11d03d3bec
