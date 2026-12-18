-- Prove2me | Theorems.hex_c8.hex_f0.Thm_PositivityTheory_Rg_BcB_F_FBL_LpowMulPf_out_smul
-- name    : PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.out_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:45:08.012008+00:00
-- url     : https://prove2.me/theorems/c8f0bf8e-ca12-56d4-815c-64c14f66f801
-- title:
--   Lpow Mul Pf: out smul
-- statement:
--   The Lpow Mul Pf construction uses the out smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/LpowMulPf.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HermitianConvolution/LpowMulPf.lean#L20-L25

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Definitions.hex_75.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelExistsBis
import Definitions.hex_c9.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_LpowMulPf
import Theorems.hex_4a.hex_60.Thm_Formalism_IndefR_Links_Tw_out_smul
import Theorems.hex_42.hex_65.Thm_Formalism_UG_P_out_smul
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

theorem PositivityTheory.Rg.BcB.F.FBL.LpowMulPf.out_smul {H : Type} [Group H] (L : Subgroup H) (h : H) (z : H ⧸ L) :
    ∃ c ∈ L, (h • z : H ⧸ L).out = h * z.out * c := by sorry
