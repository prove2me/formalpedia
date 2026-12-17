-- Prove2me | Theorems.hex_a1.hex_d0.Thm_PositivityTheory_SiegelWeilFormula_Ald_opBox_of
-- name    : PositivityTheory.SiegelWeilFormula.Ald.opBox_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T21:49:36.455706+00:00
-- url     : https://prove2.me/theorems/a1d06417-bfc3-5e67-a048-872960cb1ac4
-- title:
--   Ald: op Box of
-- statement:
--   The Ald construction uses the op Box of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SchrTransl.lean#L45-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SchrTransl.lean#L45-L109

import Definitions.hex_1f.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SubSplit
import Mathlib
import Definitions.hex_09.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZero
import Definitions.hex_47.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzPointValuesAdmittedStatement
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_12.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactor
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_7e.hex_a9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SchrTransl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.SiegelWeilFormula.Ald.opBox_of (hP : PartCharInv) (hS : SliceFacts) : OpBox := by sorry
