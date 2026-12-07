-- Prove2me | Theorems.hex_d3.hex_86.Thm_GlobalTheory_DblBoxHaar_isAddFundamentalDomain_blocks
-- name    : GlobalTheory.DblBoxHaar.isAddFundamentalDomain_blocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:53:55.341513+00:00
-- url     : https://prove2.me/theorems/d3869da6-26fc-573b-9a09-f2c6da2eb343
-- title:
--   Dbl Box Haar: is Add Fundamental Domain blocks
-- statement:
--   The Dbl Box Haar construction uses the is Add Fundamental Domain blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceBoxProductInnerFactorizes.lean#L25-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledSpaceBoxProductInnerFactorizes.lean#L25-L56

import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOOneOne
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceBoxProductInnerFactorizes
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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

theorem GlobalTheory.DblBoxHaar.isAddFundamentalDomain_blocks (e : G ≃ᵐ H × H) (he : ∀ x y, e (x + y) = e x + e y)
    (Γ : AddSubgroup G) (Λ : AddSubgroup H) (h1 : ∀ g ∈ Γ, (e g).1 ∈ Λ) (h2 : ∀ g ∈ Γ, (e g).2 ∈ Λ)
    (h3 : ∀ a ∈ Λ, ∀ b ∈ Λ, e.symm (a, b) ∈ Γ) (μ₁ : Measure H) [SigmaFinite μ₁] (𝓕₁ : Set H)
    (h : IsAddFundamentalDomain Λ 𝓕₁ μ₁) :
    IsAddFundamentalDomain Γ (e ⁻¹' (𝓕₁ ×ˢ 𝓕₁)) ((μ₁.prod μ₁).map e.symm) := by sorry
