-- Prove2me | Theorems.hex_90.hex_a7.Thm_UpperTheory_V_Z_Inf_parts
-- name    : UpperTheory.V.Z.Inf.parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:48:28.993865+00:00
-- url     : https://prove2.me/theorems/90a791f3-02cc-58b3-ab72-b50ddbcbf24f
-- title:
--   Inf: parts
-- statement:
--   The Inf construction uses the parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/IntegralHWMul.lean#L173-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ArchimedeanSchwartz/ArchimedeanDerivatives/IntegralHWMul.lean#L173-L222

import Definitions.hex_99.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ShiftOf
import Definitions.hex_4f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDIsTestAndIntegralParts
import Definitions.hex_c7.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ArchimedeanSchwartz_ArchimedeanDerivatives_IntegralHWMul
import Theorems.hex_ff.hex_f0.Thm_GlobalTheory_HenQ_DetDParts_fderiv_fderiv_comm
import Theorems.hex_d0.hex_33.Thm_GlobalTheory_HenQ_DetDParts_integrable_mul_of_tsupport
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_HenQ_DetDParts_integral_partial_mul
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_HenQ_DetDParts_top_add_one_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep
open scoped ContDiff
open GlobalTheory.HenQ.DetDParts (top_add_one_le fderiv_fderiv_comm integrable_mul_of_tsupport integral_partial_mul)
open UpperTheory.V.Z.Inf

theorem UpperTheory.V.Z.Inf.parts :
    UpperTheory.V.Z.Inf.Parts := by sorry
