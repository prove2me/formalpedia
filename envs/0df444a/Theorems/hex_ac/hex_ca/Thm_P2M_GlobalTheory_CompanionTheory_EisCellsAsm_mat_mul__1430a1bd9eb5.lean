-- Prove2me | Theorems.hex_ac.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_EisCellsAsm_mat_mul__1430a1bd9eb5
-- name    : P2M_GlobalTheory_CompanionTheory_EisCellsAsm_mat_mul__1430a1bd9eb5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:46:42.569911+00:00
-- url     : https://prove2.me/theorems/acca1fe8-e3da-5479-8536-c05d9d75d36b
-- title:
--   P2 M Global Theory Companion Theory Eis Cells Asm mat mul  1430a1bd9eb5: P2 M Global Theory Companion Theory Eis Cells Asm mat mul  1430a1bd9eb5
-- statement:
--   The P2 M Global Theory Companion Theory Eis Cells Asm mat mul  1430a1bd9eb5 construction uses the P2 M Global Theory Companion Theory Eis Cells Asm mat mul  1430a1bd9eb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCellsDecomposition.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinCellsDecomposition.lean#L59-L60

import Definitions.hex_f2.hex_cd.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_Unfold2
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCellsDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCellsAsm
variable {D : D7} {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_EisCellsAsm_mat_mul__1430a1bd9eb5 (x y : G D n) : mat (x * y) = mat x * mat y := by sorry

alias «GlobalTheory».«CompanionTheory».«EisCellsAsm».«mat_mul'» := P2M_GlobalTheory_CompanionTheory_EisCellsAsm_mat_mul__1430a1bd9eb5
