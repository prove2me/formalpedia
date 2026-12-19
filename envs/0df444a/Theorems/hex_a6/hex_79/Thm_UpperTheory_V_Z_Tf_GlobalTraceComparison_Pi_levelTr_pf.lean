-- Prove2me | Theorems.hex_a6.hex_79.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Pi_levelTr_pf
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.levelTr_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:15:57.281433+00:00
-- url     : https://prove2.me/theorems/a679dd26-769e-5e64-9ba7-f1e867061890
-- title:
--   Pi: level Tr pf
-- statement:
--   The Pi construction uses the level Tr pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PLevelTr.lean#L69-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PLevelTr.lean#L69-L107

import Definitions.hex_83.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_SlotBasic
import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_75.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedOpenSubgroupGLw
import Definitions.hex_ea.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PLevelTr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.Zero.ConvolutionTheory.EB
open scoped Classical
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Tf UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.levelTr_pf : UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.admitted → ZTr → SeenTr → TTr → LevelTr := by sorry
