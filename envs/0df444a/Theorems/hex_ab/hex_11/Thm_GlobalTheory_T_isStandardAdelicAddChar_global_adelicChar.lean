-- Prove2me | Theorems.hex_ab.hex_11.Thm_GlobalTheory_T_isStandardAdelicAddChar_global_adelicChar
-- name    : GlobalTheory.T.isStandardAdelicAddChar_global_adelicChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:55.734803+00:00
-- url     : https://prove2.me/theorems/ab118828-1144-58eb-9c86-f80c8ea25a4b
-- title:
--   T: is Standard Adelic Add Char global adelic Char
-- statement:
--   The T construction uses the is Standard Adelic Add Char global adelic Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsStandardAdelicAddCharGlobalAdelicCharStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsStandardAdelicAddCharGlobalAdelicCharStatement.lean#L9-L10

import Mathlib
import Definitions.hex_51.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStandardAdelicAddCharGlobalAdelicChar
import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_f0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStandardAdelicAddCharGlobalAdelicCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isStandardAdelicAddChar_global_adelicChar : ∀ (E : Type) [Field E] [NumberField E], GlobalTheory.CuspGeneric.StdPsi (Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar E)) := by sorry
