-- Prove2me | Theorems.hex_a0.hex_1a.Thm_GlobalTheory_CompanionTheory_SemiClass_semiCls
-- name    : GlobalTheory.CompanionTheory.SemiClass.semiCls
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:42.06368+00:00
-- url     : https://prove2.me/theorems/a01a0098-80ea-5b69-aac2-c6c9e0fff27a
-- title:
--   Semi Class: semi Cls
-- statement:
--   The Semi Class construction uses the semi Cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemisimpleClassificationReal.lean#L186-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemisimpleClassificationReal.lean#L186-L209

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
import Definitions.hex_3a.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemisimpleClassificationReal
import Theorems.hex_f1.hex_ef.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_K_act
import Theorems.hex_a6.hex_36.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_adC_diag_ne
import Theorems.hex_09.hex_95.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_sum_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SemiClass
open GlobalTheory.CompanionTheory.PairMult.TopK (K_act sum_diag adC_diag_ne)

theorem GlobalTheory.CompanionTheory.SemiClass.semiCls : SemiCls := by sorry
