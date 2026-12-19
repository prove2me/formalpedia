-- Prove2me | Theorems.hex_5b.hex_c0.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Cusp_stepT
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp.stepT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:16:29.989531+00:00
-- url     : https://prove2.me/theorems/5bc0db1f-2570-541c-8c38-20b29ce2cd65
-- title:
--   Cusp: step T
-- statement:
--   The Cusp construction uses the step T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/EigTOf.lean#L38-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/CuspidalContribution/EigTOf.lean#L38-L96

import Definitions.hex_32.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_LevShrink
import Definitions.hex_e0.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_CuspSupportOf
import Definitions.hex_05.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_CuspidalContribution_EigTOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.LFun UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp
open UpperTheory.V.Cj.S Formalism.UG.P
open GroundTheory.Automorphic.AutomorphicForm (constantTerm)
open PositivityTheory.Rg.BcB.SpectralAccumulation (TypeB)

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Cusp.stepT :
    IwaT → SliceT → StabT → StepT := by sorry
