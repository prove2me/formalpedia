-- Prove2me | Theorems.hex_cb.hex_aa.Thm_UpperTheory_V_Z_Mult_Pi_levelTrA
-- name    : UpperTheory.V.Z.Mult.Pi.levelTrA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:17:15.134299+00:00
-- url     : https://prove2.me/theorems/cbaa9eaf-effd-5d3a-9e6a-56e72e24593c
-- title:
--   Pi: level Tr A
-- statement:
--   The Pi construction uses the level Tr A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/LevelTrA.lean#L69-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/LevelTrA.lean#L69-L107

import Definitions.hex_b1.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LevelTrAAlt
import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_75.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedOpenSubgroupGLw
import Definitions.hex_7b.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LevelTrA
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

theorem UpperTheory.V.Z.Mult.Pi.levelTrA : UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.admitted → UpperTheory.V.Z.Mult.Pi.ZTrA → UpperTheory.V.Z.Mult.Pi.SeenTrA → TTr → UpperTheory.V.Z.Mult.Pi.LevelTrA := by sorry
