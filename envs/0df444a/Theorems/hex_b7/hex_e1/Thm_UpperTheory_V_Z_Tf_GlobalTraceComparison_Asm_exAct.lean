-- Prove2me | Theorems.hex_b7.hex_e1.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Asm_exAct
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.exAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:18:50.279013+00:00
-- url     : https://prove2.me/theorems/b7e1ab25-21c2-514c-a8c0-03e04b138c27
-- title:
--   Asm: ex Act
-- statement:
--   The Asm construction uses the ex Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/HintMulEqConv.lean#L105-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/HintMulEqConv.lean#L105-L118

import Definitions.hex_18.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_ShiftSupport
import Definitions.hex_67.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_HintSph
import Definitions.hex_75.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedOpenSubgroupGLw
import Definitions.hex_7f.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SphericalVectorMemFixedRight
import Definitions.hex_ee.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_HintMulEqConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.PRep GlobalTheory.BCT GlobalTheory.LFun
open Formalism.UG (Hecke IsCommensurated Tj Ov qV IsUnifV dosetInd)
open scoped Classical
open UpperTheory.V.Z.Tf.GlobalTraceComparison

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.exAct :
    UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.ExAct := by sorry
