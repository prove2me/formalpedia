-- Prove2me | Theorems.hex_bd.hex_54.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_core_bdd10c7b7062
-- name    : P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_core_bdd10c7b7062
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:45.628467+00:00
-- url     : https://prove2.me/theorems/bd542623-af58-54c6-9601-26b986700dbc
-- title:
--   P2 M Ground Theory Heights  Heights Slice Level Set Smooth core bdd10c7b7062: P2 M Ground Theory Heights  Heights Slice Level Set Smooth core bdd10c7b7062
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Level Set Smooth core bdd10c7b7062 construction uses the P2 M Ground Theory Heights  Heights Slice Level Set Smooth core bdd10c7b7062 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSetSmooth.lean#L115-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceLevelSetSmooth.lean#L115-L222

import Mathlib
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_a3.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormGradDensNonneg
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_1b.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_d0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSetSmooth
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
open GroundTheory.Heights₂.Heights.SliceLevelSetSmooth
variable {ψ : ℝ → ℝ}

theorem P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_core_bdd10c7b7062 {n e : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
    (hS : StokesOnChart.Statement) (hchain : MaDensChain.Statement) (hCM : ChartMassCompact.Statement)
    (hI : I.IsPrime) (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = (e + 1 : ℕ))
    (hA : IsFiniteProjection I A) (L : (Fin n → ℂ) → ℝ) (hL : SmoothNear (zeroSet I) L)
    (hLK : ∀ c : ℝ, ∃ K : Set (Fin n → ℂ), IsCompact K ∧ ∀ x ∉ K, c < L x)
    (hpos : ∀ y x s, x ∈ fibre I A y → IsSheetAt I A x s →
      0 ≤ gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y)
    (hMint : Integrable (chartAbsDens I A (fun _ => 1) (fun _ => L)))
    (ψ : ℝ → ℝ) (hψs : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ r, 0 ≤ ψ r) :
    Integrable (fun y => sheetSum I A (fun x s =>
        |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) ∧
      (∫ y, sheetSum I A (fun x s =>
        |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) ≤
        (∫ y, chartAbsDens I A (fun _ => 1) (fun _ => L) y) * ∫ r, |ψ r| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceLevelSetSmooth».«core» := P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_core_bdd10c7b7062
