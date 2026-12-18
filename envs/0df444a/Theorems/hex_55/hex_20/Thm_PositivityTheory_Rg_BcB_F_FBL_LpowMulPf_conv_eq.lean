-- Prove2me | Theorems.hex_55.hex_20.Thm_PositivityTheory_Rg_BcB_F_FBL_LpowMulPf_conv_eq
-- name    : PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.conv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:34:57.795879+00:00
-- url     : https://prove2.me/theorems/55206623-deb7-5537-9ef3-3794c06339e1
-- title:
--   Lpow Mul Pf: conv eq
-- statement:
--   The Lpow Mul Pf construction uses the conv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/LpowMulPf.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/LpowMulPf.lean#L35-L41

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Definitions.hex_75.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelExistsBis
import Definitions.hex_c9.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_LpowMulPf
import Theorems.hex_00.hex_a6.Thm_PositivityTheory_Rg_BcB_F_FinConv_conv_eq
import Theorems.hex_44.hex_7d.Thm_PositivityTheory_Rg_BcB_F_FinConv_cv_hecke

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.BCT PositivityTheory.Rg.BcB.F.Eig
open scoped Classical
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FBL
open PositivityTheory.Rg.BcB.F.FBL.LpowMulPf
open PositivityTheory.Rg.BcB.F.FinConv (cv cv_hecke)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (K K' : Subgroup H)
variable {K K'}

theorem PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.conv_eq (hKK : K' ≤ K) (hN : K'.relIndex K ≠ 0) (f₁ f₂ : H → ℂ) (h₁ : ∀ x, ∀ k ∈ K', f₁ (x * k) = f₁ x)
    (h₂ : ∀ k ∈ K', ∀ x, f₂ (k * x) = f₂ x) (y : H) :
    cv K f₁ f₂ y = ((K'.relIndex K : ℕ) : ℂ)⁻¹ * ∑ᶠ q : H ⧸ K', f₁ q.out * f₂ (q.out⁻¹ * y) := by sorry
