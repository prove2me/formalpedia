-- Prove2me | Theorems.hex_77.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_chart__421eeea4bdb5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_chart__421eeea4bdb5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:59:06.514867+00:00
-- url     : https://prove2.me/theorems/775f585a-1c53-483c-882f-ee27bf8a4c0f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model exists chart  421eeea4bdb5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Mode
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model exists chart  421eeea4bdb5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model exists chart  421eeea4bdb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowMulInvMemLatOf.lean#L248-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowMulInvMemLatOf.lean#L248-L268

import Mathlib
import Definitions.hex_57.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestMore
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_1a.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemSpanOfMemIdealMod
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_b3.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPowMulInvMemLatOf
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.PullSecsModel
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
  {K₀ : Type} [Fintype K₀] [DecidableEq K₀] {ι₀ : K₀ → Type} [∀ k, Fintype (ι₀ k)]
  {y₁ : (Σ k, ι₁ k) → Ω} {y₀ : (Σ k, ι₀ k) → Ω} {k₀ : K₀} {N N' : ℕ} {e : ι₀ k₀ ≃ Fin (N + 1)}
  {x' : Fin (N' + 1) → Ω}
omit [Fintype K₁] [∀ k, Fintype (ι₁ k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_chart__421eeea4bdb5 (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y₀ k₀) (i' : Fin (N' + 1)) {i : Fin (N + 1)}
    (hi : baseVec y₀ k₀ e i ≠ 0) (P : Ideal (pairRing S x' (baseVec y₀ k₀ e) i' i)) [P.IsPrime] :
    ∃ f : ReciprocityTheory.ChartRestriction.G.Geo.chartRing S (baseVec y₀ k₀ e) i, (f : Ω) ≠ 0 ∧ ∃ d : ∀ k, ι₀ k, (∀ k, y₀ ⟨k, d k⟩ ≠ 0) ∧
      chartRingOver S y₀ d ≤ powMulMem _ (f : Ω) f.2 ∧
      chartRingOver S y₀ d ≤ fracSub (pairRing S x' (baseVec y₀ k₀ e) i' i) P ∧
      ∀ n : ℕ, ((f : Ω) ^ n)⁻¹ ∈ fracSub (pairRing S x' (baseVec y₀ k₀ e) i' i) P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PullSecsModel».«exists_chart₀» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_exists_chart__421eeea4bdb5
