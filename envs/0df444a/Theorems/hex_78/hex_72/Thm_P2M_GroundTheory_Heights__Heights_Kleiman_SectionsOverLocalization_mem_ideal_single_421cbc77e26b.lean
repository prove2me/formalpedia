-- Prove2me | Theorems.hex_78.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_ideal_single_421cbc77e26b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_ideal_single_421cbc77e26b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:17.598186+00:00
-- url     : https://prove2.me/theorems/78724c75-f685-5a0f-8b19-0ee1d1e9562e
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem ideal single 421cbc77e26b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem ideal single 421cbc77e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem ideal single 421cbc77e26b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem ideal single 421cbc77e26b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemSpanOfMemIdealMod.lean#L127-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemSpanOfMemIdealMod.lean#L127-L146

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_ideal_single_421cbc77e26b (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀) (β : K → ℤ) (c : ℤ)
    {J : Ideal (MRingOver S ι)} {i : Fin (N + 1)} (hi : baseVec y k₀ e i ≠ 0) {u : Ω}
    (hu : u ∈ (((TranslateEq.ofSecond (bundleOfDeg (e := e) hy β)).twist (Kleiman.twistSys S (baseVec y k₀ e) c)).twist
      (Kleiman.idealSys (baseVec y k₀ e) (satIdeal S y k₀ e J))).sub (Kleiman.singleChart hi))
    {d : ∀ k, ι k} (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) :
    u * genInv y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) d ∈
      Submodule.span (overRing (S := S) y k₀ e d i) (dehom S y J d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_ideal_single» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_ideal_single_421cbc77e26b
