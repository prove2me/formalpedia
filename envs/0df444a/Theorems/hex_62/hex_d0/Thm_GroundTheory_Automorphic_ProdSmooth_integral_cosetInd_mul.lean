-- Prove2me | Theorems.hex_62.hex_d0.Thm_GroundTheory_Automorphic_ProdSmooth_integral_cosetInd_mul
-- name    : GroundTheory.Automorphic.ProdSmooth.integral_cosetInd_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:24:29.516891+00:00
-- url     : https://prove2.me/theorems/62d0d038-9656-51d7-a0a2-5e474beac626
-- title:
--   Prod Smooth: integral coset Ind mul
-- statement:
--   The Prod Smooth construction uses the integral coset Ind mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L202-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AdelicDixmierMalliavinProduct.lean#L202-L233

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

theorem GroundTheory.Automorphic.ProdSmooth.integral_cosetInd_mul [MeasurableSpace B] [BorelSpace B] (μB : Measure B)
    [μB.IsMulLeftInvariant] (V : Subgroup B) (hVo : IsOpen (V : Set B)) (b y : B) :
    ∫ b', cosetInd V b b' * cosetInd V 1 (b'⁻¹ * y) ∂μB = (μB.real V : ℂ) * cosetInd V b y := by sorry
