-- Prove2me | Theorems.hex_57.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_latOf_b90cdaf55fed
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_latOf_b90cdaf55fed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:26:14.534443+00:00
-- url     : https://prove2.me/theorems/57d4fa49-034d-51d2-a061-c97d9f07ac09
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem lat Of b90cdaf55fed: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem lat Of b90cdaf55fed
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem lat Of b90cdaf55fed construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem lat Of b90cdaf55fed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockBase.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockBase.lean#L108-L111

import Mathlib
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_73.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqBundle
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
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
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra S Ω]
variable (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
variable {y k₀ e}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_latOf_b90cdaf55fed (β : K → ℤ) (i : Fin (N + 1)) (t : Ω) :
    t ∈ latOf (S := S) y k₀ e β i ↔
      ∀ d : ∀ k, ι k, (∀ k, y ⟨k, d k⟩ ≠ 0) → t * genInv y β d ∈ overRing (S := S) y k₀ e d i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_latOf» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_latOf_b90cdaf55fed
