-- Prove2me | Theorems.hex_9c.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_secOver_of_mem_pullSecs_d7297ca82cba
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_secOver_of_mem_pullSecs_d7297ca82cba
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:56:28.971176+00:00
-- url     : https://prove2.me/theorems/9c637a77-a017-57ef-b82d-6faae8e2f7b3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model mem sec Over of mem pull Secs d7297ca82cba: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localizatio
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model mem sec Over of mem pull Secs d7297ca82cba construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Pull Secs Model mem sec Over of mem pull Secs d7297ca82cba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowMulInvMemLatOf.lean#L270-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsPowMulInvMemLatOf.lean#L270-L294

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_secOver_of_mem_pullSecs_d7297ca82cba [IsNoetherianRing S] (hy : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y₀ k₀)
    (hsame : IndefiniteRowSideFullHecke.Kleiman2.SameModel S y₁ (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x')) (β : K₀ → ℤ)
    (Q : Kleiman.LineBundle S (baseVec y₀ k₀ e))
    (hQ : ∀ c : ℤ, (Q.twist (Kleiman.twistSys S (baseVec y₀ k₀ e) c)).secs =
      secOver S y₀ (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀))
    (t : Ω) (ht : t ∈ Kleiman.pullSecs x' Q.toSubSystem) :
    t ∈ secOver S (IndefiniteRowSideFullHecke.Kleiman2.joinVec y₁ y₀) (IndefiniteRowSideFullHecke.Kleiman2.pullDeg β) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«PullSecsModel».«mem_secOver_of_mem_pullSecs» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PullSecsModel_mem_secOver_of_mem_pullSecs_d7297ca82cba
