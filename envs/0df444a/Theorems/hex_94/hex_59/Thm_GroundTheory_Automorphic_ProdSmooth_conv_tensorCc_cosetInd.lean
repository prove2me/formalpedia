-- Prove2me | Theorems.hex_94.hex_59.Thm_GroundTheory_Automorphic_ProdSmooth_conv_tensorCc_cosetInd
-- name    : GroundTheory.Automorphic.ProdSmooth.conv_tensorCc_cosetInd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:25.676887+00:00
-- url     : https://prove2.me/theorems/945931cc-0915-5001-81d0-7c9985f9c513
-- title:
--   Prod Smooth: conv tensor Cc coset Ind
-- statement:
--   The Prod Smooth construction uses the conv tensor Cc coset Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L235-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L235-L270

import Mathlib
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_c1.hex_ae.Def_GroundTheory_AutomorphicForms_AdelicDixmierMalliavinProduct
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GroundTheory.Automorphic.ProdSmooth.conv_tensorCc_cosetInd (e : G ≃ₜ* A × B) (μ : Measure G) [μ.IsHaarMeasure]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
    (μA : Measure A) [μA.IsHaarMeasure] (μB : Measure B) [μB.IsHaarMeasure] (c : NNReal)
    (hc : ∀ F : G → ℂ, ∫ x, F x ∂μ = (c : ℂ) * ∫ p, F (e.symm p) ∂(μA.prod μB))
    (V : Subgroup B) (hVo : IsOpen (V : Set B)) (hVc : IsCompact (V : Set B)) (b : B)
    {u u' : A → ℂ} (hu : Continuous u) (hu' : Continuous u') (huc : HasCompactSupport u)
    (huc' : HasCompactSupport u') (x : G) :
    conv μ (tensorCc e u (cosetInd V b) hu (continuous_cosetInd V hVo b) huc
        (hasCompactSupport_cosetInd V hVc b))
      (tensorCc e u' (cosetInd V 1) hu' (continuous_cosetInd V hVo 1) huc'
        (hasCompactSupport_cosetInd V hVc 1)) x =
      (c : ℂ) * (groupConv μA u u' (e x).1 * ((μB.real V : ℂ) * cosetInd V b (e x).2)) := by sorry
