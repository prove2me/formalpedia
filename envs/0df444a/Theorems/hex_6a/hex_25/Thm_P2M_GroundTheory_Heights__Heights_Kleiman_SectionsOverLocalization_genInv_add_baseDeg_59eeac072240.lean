-- Prove2me | Theorems.hex_6a.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:58.774474+00:00
-- url     : https://prove2.me/theorems/6a257e90-ce85-5472-956c-994da99bd916
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization gen Inv add base Deg 59eeac072240: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization gen Inv add base Deg 59
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization gen Inv add base Deg 59eeac072240 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization gen Inv add base Deg 59eeac072240 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockBase.lean#L116-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockBase.lean#L116-L132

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240 (β : K → ℤ) (c : ℤ) {d : ∀ k, ι k} (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) :
    genInv y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) d = genInv y β d * y ⟨k₀, d k₀⟩ ^ (-c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«genInv_add_baseDeg» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_genInv_add_baseDeg_59eeac072240
