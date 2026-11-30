-- Prove2me | Theorems.hex_d2.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_foldTensor_0a93f6655f13
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_foldTensor_0a93f6655f13
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:35:17.825125+00:00
-- url     : https://prove2.me/theorems/d2f27b0a-275c-53ae-a40b-d01c678afcd8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises fold Tensor 0a93f6655f13: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises fold Tensor 0a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises fold Tensor 0a93f6655f13 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises fold Tensor 0a93f6655f13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FoldTensorToSubSystem.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FoldTensorToSubSystem.lean#L32-L46

import Mathlib
import Definitions.hex_65.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastMore
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_47.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FoldTensorToSubSystem
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_foldTensor_0a93f6655f13 (hT : TensorRealises.Statement)
    {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Ω : Type} [Field Ω] [Algebra F Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
    (hmod : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀) {n : ℕ}
    (L : Fin n → Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) (δ : Fin n → K → ℤ)
    (hL : ∀ i, BundleRealises y k₀ (L i) (δ i)) (l : List (Fin n)) :
    ∀ (Q : Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)) (β : K → ℤ),
      BundleRealises y k₀ Q β → BundleRealises y k₀ (foldTensor L l Q) (β + (l.map δ).sum) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«realises_foldTensor» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_foldTensor_0a93f6655f13
