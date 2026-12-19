-- Prove2me | Theorems.hex_b5.hex_3b.Thm_UpperTheory_V_Z_Tf_GlobalTraceComparison_Asm_rChoice
-- name    : UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.rChoice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T01:18:27.086142+00:00
-- url     : https://prove2.me/theorems/b53b1998-2c67-5951-89ba-dcb7cd911165
-- title:
--   Asm: r Choice
-- statement:
--   The Asm construction uses the r Choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/RChoice.lean#L13-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/GlobalTraceComparison/TraceAsymptotics/RChoice.lean#L13-L74

import Definitions.hex_7a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_SplitLineAlt
import Definitions.hex_e0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspRepSatakeIffLocalComponentSatake
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_FormsFiniteGL
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MuCharacterExists
import Definitions.hex_7e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_RChoice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open UpperTheory.V.Af.Bc (cPl)
open UpperTheory.V.Z.Tf.GlobalTraceComparison UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm

theorem UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.rChoice :
    UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.RChoice := by sorry
