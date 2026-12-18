-- Prove2me | Theorems.hex_c3.hex_13.Thm_PositivityTheory_Rg_BcB_F_FBL_LpowMulPf_one_left
-- name    : PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.one_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:38:18.64117+00:00
-- url     : https://prove2.me/theorems/c313bc4d-eeb4-54b3-98a2-d5b55937273a
-- title:
--   Lpow Mul Pf: one left
-- statement:
--   The Lpow Mul Pf construction uses the one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/LpowMulPf.lean#L43-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/LpowMulPf.lean#L43-L55

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Definitions.hex_75.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelExistsBis
import Definitions.hex_c9.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_LpowMulPf
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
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

theorem PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.one_left (hKK : K' ≤ K) (hN : K'.relIndex K ≠ 0) (f : H → ℂ) (h : ∀ k ∈ K', ∀ x, f (k * x) = f x) :
    cv K (one K K') f = f := by sorry
