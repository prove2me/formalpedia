-- Prove2me | Theorems.hex_79.hex_5d.Thm_UpperTheory_ConvolutionTheory_T_absLast
-- name    : UpperTheory.ConvolutionTheory.T.absLast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:47:50.242142+00:00
-- url     : https://prove2.me/theorems/795d611a-6b18-5926-a5d5-91e0dd6cd4e1
-- title:
--   T: abs Last
-- statement:
--   The T construction uses the abs Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/AbsLast.lean#L40-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/AbsLast.lean#L40-L93

import Mathlib
import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_68.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_PowIndep
import Definitions.hex_90.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CharIndep
import Definitions.hex_6d.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IrreducibleAdmissibleGL
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_44.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_AbsLast
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped Classical
open UpperTheory.ConvolutionTheory.T.AbsoluteValueFixed

theorem UpperTheory.ConvolutionTheory.T.absLast :
    UpperTheory.ConvolutionTheory.T.AbsLast := by sorry
