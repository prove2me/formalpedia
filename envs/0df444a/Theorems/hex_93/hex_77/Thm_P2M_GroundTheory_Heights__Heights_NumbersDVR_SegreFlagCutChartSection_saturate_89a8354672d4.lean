-- Prove2me | Theorems.hex_93.hex_77.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_saturate_89a8354672d4
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_saturate_89a8354672d4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:14:22.819468+00:00
-- url     : https://prove2.me/theorems/9377b68f-5670-583b-acd5-5772db4409ec
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section saturate 89a8354672d4: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section saturate 89a8354672d4
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section saturate 89a8354672d4 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Chart Section saturate 89a8354672d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionTools.lean#L121-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutChartSectionTools.lean#L121-L196

import Mathlib
import Definitions.hex_90.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutChartSection
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
variable {K₁ K₂ : Type} [Fintype K₁] [DecidableEq K₁] [Fintype K₂] [DecidableEq K₂] {ι₂ : K₂ → Type}
  [∀ k, Fintype (ι₂ k)] {O : Type} [CommRing O] {Φ : Type} [Field Φ] [Algebra O Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_saturate_89a8354672d4 (j : K₁ ↪ K₂) (o₀ : K₁) (pt : (Σ k, ι₂ k) → Φ) (lam u D : MRing ι₂ O) (nD : ℕ)
    (hD : u ∣ D ^ nD) (e : K₂ → ℕ) (g : (Σ k, ι₂ (j k)) → MRing ι₂ O)
    (hg₁ : ∀ p, p.1 ≠ o₀ → g p = X (FieldNumbers.blockIncl j ι₂ p))
    (hg₂ : ∀ p, p.1 = o₀ → IsWeightedHomogeneous (blockWeight ι₂) (g p) e ∧
      u * X (FieldNumbers.blockIncl j ι₂ p) - g p ∈ Ideal.span {lam})
    (I : Ideal (MRing (fun k => ι₂ (j k)) O)) (hI : IsMultiHomogIdeal I)
    (hvan : ∀ q ∈ I, aeval (fun p => aeval pt (g p)) q = 0) :
    ∀ q ∈ I, ∃ n : ℕ, D ^ n * rename (FieldNumbers.blockIncl j ι₂) q ∈ pointIdeal O pt ⊔ Ideal.span {lam} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutChartSection».«saturate» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_saturate_89a8354672d4
