-- Prove2me | Theorems.hex_76.hex_4b.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Pi_pSupp_pf
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.pSupp_pf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:38:21.096081+00:00
-- url     : https://prove2.me/theorems/764b56de-220e-5e2a-98f5-a9fd4e5063ce
-- title:
--   Pi: p Supp pf
-- statement:
--   The Pi construction uses the p Supp pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PPSupp.lean#L139-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/AutomorphicRepresentations/PPSupp.lean#L139-L193

import Definitions.hex_7d.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_EvalBasis
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_3d.hex_08.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiInvTop
import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Definitions.hex_63.hex_e5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulMemLp
import Definitions.hex_1b.hex_70.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulLinearAe
import Definitions.hex_88.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulFunctionAe
import Definitions.hex_66.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationFunction
import Definitions.hex_28.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationNormBound
import Definitions.hex_39.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_AutomorphicRepresentations_PPSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi DiscreteGroups.T1.G
open UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.PS PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc MeasureTheory
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Pi.pSupp_pf :
    PSupp := by sorry
