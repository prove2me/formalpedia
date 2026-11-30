-- Prove2me | Theorems.hex_cb.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_mem_idealMod_47d4f26b4e71
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_mem_idealMod_47d4f26b4e71
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:17.640401+00:00
-- url     : https://prove2.me/theorems/cb5250a1-34ed-5e7d-a43d-7f1c747d65d6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of mem ideal Mod 47d4f26b4e71: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of mem id
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of mem ideal Mod 47d4f26b4e71 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem span of mem ideal Mod 47d4f26b4e71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemSpanOfMemIdealMod.lean#L101-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemSpanOfMemIdealMod.lean#L101-L125

import Mathlib
import Definitions.hex_1c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Hyps
import Definitions.hex_e2.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsTer
import Definitions.hex_cd.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsBis
import Definitions.hex_35.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsAlt
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver mIdealOver cechZc quotPart cechMap)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomogIdeal)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_mem_idealMod_47d4f26b4e71 {J : Ideal (MRingOver S ι)} {i : Fin (N + 1)} (hi : baseVec y k₀ e i ≠ 0)
    {q : Ω} (hq : q ∈ Kleiman.idealMod (x := baseVec y k₀ e) (satIdeal S y k₀ e J) (Kleiman.singleChart hi))
    {d : ∀ k, ι k} (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) :
    q ∈ Submodule.span (overRing (S := S) y k₀ e d i) (dehom S y J d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_span_of_mem_idealMod» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_span_of_mem_idealMod_47d4f26b4e71
