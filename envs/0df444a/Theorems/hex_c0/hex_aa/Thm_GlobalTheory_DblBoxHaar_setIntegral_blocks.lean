-- Prove2me | Theorems.hex_c0.hex_aa.Thm_GlobalTheory_DblBoxHaar_setIntegral_blocks
-- name    : GlobalTheory.DblBoxHaar.setIntegral_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:52:29.477482+00:00
-- url     : https://prove2.me/theorems/c0aac0d3-51e7-5591-a0cf-7f59cafd6f92
-- title:
--   Dbl Box Haar: set Integral blocks
-- statement:
--   The Dbl Box Haar construction uses the set Integral blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceBoxProductInnerFactorizes.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceBoxProductInnerFactorizes.lean#L58-L64

import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOOneOne
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceBoxProductInnerFactorizes
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
open Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat GlobalTheory.SplitWeil.matrixMeasurableSpace
noncomputable section
open GlobalTheory GlobalTheory.DblBoxHaar
open MeasureTheory Pointwise
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [MeasurableSpace G] [MeasurableSpace H]

theorem GlobalTheory.DblBoxHaar.setIntegral_blocks (e : G ≃ᵐ H × H) (μ₁ : Measure H) [SigmaFinite μ₁] (𝓕₁ : Set H) (f g : H → ℂ) :
    ∫ w in e ⁻¹' (𝓕₁ ×ˢ 𝓕₁), f (e w).1 * star (g (e w).2) ∂((μ₁.prod μ₁).map e.symm) =
      (∫ u in 𝓕₁, f u ∂μ₁) * star (∫ u in 𝓕₁, g u ∂μ₁) := by sorry
