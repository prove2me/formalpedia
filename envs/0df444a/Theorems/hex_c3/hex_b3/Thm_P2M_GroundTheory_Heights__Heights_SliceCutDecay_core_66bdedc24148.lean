-- Prove2me | Theorems.hex_c3.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_SliceCutDecay_core_66bdedc24148
-- name    : P2M_GroundTheory_Heights__Heights_SliceCutDecay_core_66bdedc24148
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:29.743745+00:00
-- url     : https://prove2.me/theorems/c3b37cad-afda-568a-85d6-a313e05b7720
-- title:
--   P2 M Ground Theory Heights  Heights Slice Cut Decay core 66bdedc24148: P2 M Ground Theory Heights  Heights Slice Cut Decay core 66bdedc24148
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Cut Decay core 66bdedc24148 construction uses the P2 M Ground Theory Heights  Heights Slice Cut Decay core 66bdedc24148 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutDecay.lean#L249-L338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceCutDecay.lean#L249-L338

import Mathlib
import Definitions.hex_fd.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutDecay
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_cc.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSet
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_7e.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceCutDecay
variable {n e : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}

theorem P2M_GroundTheory_Heights__Heights_SliceCutDecay_core_66bdedc24148 (hchain : MaDensChain.Statement) (hA : IsFiniteProjection I A) (L : (Fin n → ℂ) → ℝ)
    (hL : SmoothNear (zeroSet I) L) (hLm : Measurable L)
    (hMint : Integrable (chartAbsDens I A (fun _ => 1) (fun _ => L)))
    (hLS : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Integrable (fun y => sheetSum I A (fun x s =>
        |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) ∧
      (∫ y, sheetSum I A (fun x s => |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) ≤
        (∫ y, chartAbsDens I A (fun _ => 1) (fun _ => L) y) * ∫ r, |ψ r|) :
    ∃ C : ℝ, ∀ k : ℕ,
      (∫ y, chartAbsDens I A (fun _ => 1) (vecCons (prof ((k : ℝ) + 1) ∘ L) fun _ => L) y) ≤
          C / ((k : ℝ) + 1) ∧
        chartInt I A (fun _ => 1) (vecCons (fun x => (prof ((k : ℝ) + 1) ∘ L) x ^ 2 / 2) fun _ => L) -
            chartInt I A (prof ((k : ℝ) + 1) ∘ L) (vecCons (prof ((k : ℝ) + 1) ∘ L) fun _ => L) ≤
          C / ((k : ℝ) + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceCutDecay».«core» := P2M_GroundTheory_Heights__Heights_SliceCutDecay_core_66bdedc24148
