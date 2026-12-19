-- Prove2me | Theorems.hex_b3.hex_8f.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Pi_cvType_pf
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.cvType_pf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:28:02.361659+00:00
-- url     : https://prove2.me/theorems/b38fbf3a-aa07-5d40-8efc-fce53d892cfb
-- title:
--   Pi: cv Type pf
-- statement:
--   The Pi construction uses the cv Type pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PCvType.lean#L60-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PCvType.lean#L60-L88

import Definitions.hex_7d.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_EvalBasis
import Definitions.hex_6f.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_OrthZero
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_3d.hex_08.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvTop
import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_a9.hex_45.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_TwtrContOfMem
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_17.hex_6b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_SplitCentreMulTor
import Definitions.hex_49.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PCvType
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi UpperTheory.Zero.ConvolutionTheory.EB
open scoped Classical
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Tf UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.cvType_pf : DetZero → EvalBasis → CvType := by sorry
