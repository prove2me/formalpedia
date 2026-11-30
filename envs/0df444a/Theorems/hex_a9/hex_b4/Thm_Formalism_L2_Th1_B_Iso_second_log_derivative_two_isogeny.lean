-- Prove2me | Theorems.hex_a9.hex_b4.Thm_Formalism_L2_Th1_B_Iso_second_log_derivative_two_isogeny
-- name    : Formalism.L2.Th1.B.Iso.second_log_derivative_two_isogeny
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:24:10.083726+00:00
-- url     : https://prove2.me/theorems/a9b49701-3ab4-4d2a-81b7-21dea03c2f12
-- title:
--   Iso: second log derivative two isogeny
-- statement:
--   The Iso construction uses the second log derivative two isogeny property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/LinearCoeffLogShiftedWeierstrass.lean#L98-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/LinearCoeffLogShiftedWeierstrass.lean#L98-L129

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Iso
open PowerSeries
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
variable {K : Type} [Field K] [CharZero K]

theorem Formalism.L2.Th1.B.Iso.second_log_derivative_two_isogeny (g2 g3 e1 : K) (P : PowerSeries K) (hP : IsWp g2 g3 P)
    (he : 4 * e1 ^ 3 - g2 * e1 - g3 = 0) :
    HasSecondLogDeriv (wpShift P e1) (2 * P - 2 * (C e1 + C (3 * e1 ^ 2 - g2 / 4) * wOf e1 P)) := by sorry
