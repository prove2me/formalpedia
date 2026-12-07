-- Prove2me | Theorems.hex_c8.hex_8a.Thm_GlobalTheory_CompanionTheory_ConvMat_conv_entry
-- name    : GlobalTheory.CompanionTheory.ConvMat.conv_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:10:32.015592+00:00
-- url     : https://prove2.me/theorems/c88a76d0-b171-591c-bacf-afc9ae7fa812
-- title:
--   Conv Mat: conv entry
-- statement:
--   The Conv Mat construction uses the conv entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermConvolutionHecke.lean#L394-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermConvolutionHecke.lean#L394-L432

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Definitions.hex_d3.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLocallyConstant
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_03.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfIsOpen
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTerm
import Definitions.hex_9b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermConvolutionHecke
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConvMat
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}

theorem GlobalTheory.CompanionTheory.ConvMat.conv_entry (h : a + b = n) (w : Pl E) (K' : Subgroup (GLw n w)) (hKo : IsOpen (K' : Set (GLw n w)))
    (hKK : K' ≤ GlobalTheory.LFun.KGL w n) (hN : ∀ k ∈ GlobalTheory.LFun.KGL w n, ∀ k' ∈ K', k * k' * k⁻¹ ∈ K')
    (f₁ f₂ : GLw n w → ℂ) (h₁ : ∀ u ∈ K', ∀ g, f₁ (u * g) = f₁ g ∧ f₁ (g * u) = f₁ g)
    (h₂ : ∀ u ∈ K', ∀ g, f₂ (u * g) = f₂ g ∧ f₂ (g * u) = f₂ g)
    (c₁ : HasCompactSupport f₁) (c₂ : HasCompactSupport f₂) (x y z : GLw n w)
    (hy : y ∈ GlobalTheory.LFun.KGL w n) (hz : z ∈ GlobalTheory.LFun.KGL w n) (m : GLw a w × GLw b w)
    (T : Finset (NM a b w ⧸ uLev h w K'))
    (hT : ∀ Y : NM a b w, blk h w m (Multiplicative.toAdd Y) ∈
      ({x} : Set (GLw n w)) * (tsupport f₁ * tsupport f₂) * {z⁻¹} → (Y : NM a b w ⧸ uLev h w K') ∈ T) :
    absHalf w (m.1.val.det ^ b / m.2.val.det ^ a) *
      hint (intMat a b w) (fun Y : NM a b w => hint ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b))
        fun m' => Gf h w f₁ f₂ x y z m m' Y) =
      mconv (phi3 h w f₁ x y) (phi3 h w f₂ y z) m := by sorry
