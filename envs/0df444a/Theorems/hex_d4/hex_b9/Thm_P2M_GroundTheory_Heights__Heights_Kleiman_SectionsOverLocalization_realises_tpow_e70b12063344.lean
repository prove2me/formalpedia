-- Prove2me | Theorems.hex_d4.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_tpow_e70b12063344
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_tpow_e70b12063344
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:33:55.220666+00:00
-- url     : https://prove2.me/theorems/d4b9eb00-a37f-5e8f-8e47-19ad44e3cb1a
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises tpow e70b12063344: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises tpow e70b12063344
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises tpow e70b12063344 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises tpow e70b12063344 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/OfPowRealises.lean#L12-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/OfPowRealises.lean#L12-L26

import Mathlib
import Definitions.hex_3b.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherTail
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
import Definitions.hex_b8.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestTer
import Definitions.hex_f7.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OfPowRealises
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_tpow_e70b12063344 (hT : TensorRealises.Statement) (hB : BaseRealises.Statement)
    {F : Type} [Field F] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {Ω : Type} [Field Ω] [Algebra F Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
    (hmod : IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀) {β : K → ℤ}
    {Q : Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)} (hQ : BundleRealises y k₀ Q β) :
    ∀ p : ℕ, BundleRealises y k₀ (Q.tpow p) (p • β)
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«realises_tpow» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_tpow_e70b12063344
