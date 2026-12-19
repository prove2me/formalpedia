-- Prove2me | Theorems.hex_d7.hex_ff.Thm_UpperTheory_V_Z_Mult_Pi_zTrA
-- name    : UpperTheory.V.Z.Mult.Pi.zTrA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:28:01.817683+00:00
-- url     : https://prove2.me/theorems/d7ff2a18-ee20-544b-8aaa-4462b13aec0f
-- title:
--   Pi: z Tr A
-- statement:
--   The Pi construction uses the z Tr A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/LiftRestrict.lean#L107-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/MultiplicityOne/HeckeIntegrability/LiftRestrict.lean#L107-L216

import Definitions.hex_b1.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LevelTrAAlt
import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_fb.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_MultiplicityOne_HeckeIntegrability_LiftRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.Zero.ConvolutionTheory.EB PositivityTheory.Rg.BcB.Desc
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F

theorem UpperTheory.V.Z.Mult.Pi.zTrA :
    UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.admitted → PfHecke → ProdOp → LocComm → YLoc → ZSimple → YSwap → Isot → SimpleFix → UpperTheory.V.Z.Mult.Pi.AbsCoreA → UpperTheory.V.Z.Mult.Pi.ZTrA := by sorry
