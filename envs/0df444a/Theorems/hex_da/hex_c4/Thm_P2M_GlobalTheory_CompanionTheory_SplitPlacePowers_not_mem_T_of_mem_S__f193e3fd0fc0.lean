-- Prove2me | Theorems.hex_da.hex_c4.Thm_P2M_GlobalTheory_CompanionTheory_SplitPlacePowers_not_mem_T_of_mem_S__f193e3fd0fc0
-- name    : P2M_GlobalTheory_CompanionTheory_SplitPlacePowers_not_mem_T_of_mem_S__f193e3fd0fc0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:44:26.462209+00:00
-- url     : https://prove2.me/theorems/dac44245-c053-5c3b-bdfa-fa84acd3a2ec
-- title:
--   P2 M Global Theory Companion Theory Split Place Powers not mem T of mem S  f193e3fd0fc0: P2 M Global Theory Companion Theory Split Place Powers not mem T of mem S  f193e3fd0fc0
-- statement:
--   The P2 M Global Theory Companion Theory Split Place Powers not mem T of mem S  f193e3fd0fc0 construction uses the P2 M Global Theory Companion Theory Split Place Powers not mem T of mem S  f193e3fd0fc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratorPowSplitPlacesIdempotent.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneratorPowSplitPlacesIdempotent.lean#L19-L20

import Mathlib
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_a1.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowersDiagonalAtTBlock
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfSubsetCpt
import Definitions.hex_9e.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratorPowSplitPlacesIdempotent
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcB.F.MLM (MOk SplitPlaceGeneratorPowers SplitPowersOfIdempotents)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPlacePowers
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_SplitPlacePowers_not_mem_T_of_mem_S__f193e3fd0fc0 (d : LocData E n) (hm : MOk d) {w : Pl E} (hS : w ∈ d.S₀) : w ∉ d.T := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitPlacePowers».«not_mem_T_of_mem_S₀» := P2M_GlobalTheory_CompanionTheory_SplitPlacePowers_not_mem_T_of_mem_S__f193e3fd0fc0
