-- Prove2me | Theorems.hex_53.hex_18.Thm_P2M_GlobalTheory_KZ_AutoPin_norm_sub_le_max__7d087a9cd190
-- name    : P2M_GlobalTheory_KZ_AutoPin_norm_sub_le_max__7d087a9cd190
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:07:59.677827+00:00
-- url     : https://prove2.me/theorems/5318cdb3-0f38-5f65-b12f-d3762221681f
-- title:
--   P2 M Global Theory KZ Auto Pin norm sub le max  7d087a9cd190: P2 M Global Theory KZ Auto Pin norm sub le max  7d087a9cd190
-- statement:
--   The P2 M Global Theory KZ Auto Pin norm sub le max  7d087a9cd190 construction uses the P2 M Global Theory KZ Auto Pin norm sub le max  7d087a9cd190 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesEqOfCongruentValuesAtPrimitiveRoots.lean#L11-L13

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_d5.hex_52.Thm_P2M_Formalism_FG_CongrVAux_norm_sub_le_max__2892e70044d6
import Theorems.hex_41.hex_3c.Thm_P2M_Formalism_LT_CongrP_norm_sub_le_max__70c360a457a8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin

theorem P2M_GlobalTheory_KZ_AutoPin_norm_sub_le_max__7d087a9cd190 {l : ℕ} [Fact l.Prime] (x y : Qbar l) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by sorry

alias «GlobalTheory».«KZ».«AutoPin».«norm_sub_le_max'» := P2M_GlobalTheory_KZ_AutoPin_norm_sub_le_max__7d087a9cd190
