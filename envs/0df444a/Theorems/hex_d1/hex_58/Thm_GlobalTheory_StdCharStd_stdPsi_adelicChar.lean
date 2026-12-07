-- Prove2me | Theorems.hex_d1.hex_58.Thm_GlobalTheory_StdCharStd_stdPsi_adelicChar
-- name    : GlobalTheory.StdCharStd.stdPsi_adelicChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:04:00.86129+00:00
-- url     : https://prove2.me/theorems/d158b904-2cbb-54ba-afe6-4e06913e69bb
-- title:
--   Std Char Std: std Psi adelic Char
-- statement:
--   The Std Char Std construction uses the std Psi adelic Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsStandardAdelicAddCharGlobalAdelicChar.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsStandardAdelicAddCharGlobalAdelicChar.lean#L11-L13

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_51.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsStandardAdelicAddCharGlobalAdelicChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.StdCharStd

theorem GlobalTheory.StdCharStd.stdPsi_adelicChar : ∀ (E : Type) [Field E] [NumberField E],
    GlobalTheory.CuspGeneric.StdPsi (Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar E)) := by sorry
