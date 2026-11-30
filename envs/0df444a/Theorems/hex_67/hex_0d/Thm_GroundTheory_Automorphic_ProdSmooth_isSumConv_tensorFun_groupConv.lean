-- Prove2me | Theorems.hex_67.hex_0d.Thm_GroundTheory_Automorphic_ProdSmooth_isSumConv_tensorFun_groupConv
-- name    : GroundTheory.Automorphic.ProdSmooth.isSumConv_tensorFun_groupConv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:35.896532+00:00
-- url     : https://prove2.me/theorems/670d9952-fb76-53b6-932b-cf4a897cf7e9
-- title:
--   Prod Smooth: is Sum Conv tensor Fun group Conv
-- statement:
--   The Prod Smooth construction uses the is Sum Conv tensor Fun group Conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L292-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L292-L329

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open Set MeasureTheory Measure Topology Pointwise
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.Automorphic.ProdSmooth
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {A : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
  {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G]

theorem GroundTheory.Automorphic.ProdSmooth.isSumConv_tensorFun_groupConv (h : IsExpLieAlgebra A 𝔤) (e : G ≃ₜ* A × B)
    (μ : Measure G) [μ.IsHaarMeasure] [MeasurableSpace A] [BorelSpace A] (μA : Measure A)
    [μA.IsHaarMeasure] {φ ψ : A → ℂ} (hφ : letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ φ)
    (hφc : HasCompactSupport φ) (hψ : letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ ψ)
    (hψc : HasCompactSupport ψ) (V : Subgroup B) (hVo : IsOpen (V : Set B))
    (hVc : IsCompact (V : Set B)) (b : B) :
    IsSumConv μ (IsSmooth h e) (tensorFun e (groupConv μA φ ψ) (cosetInd V b)) := by sorry
