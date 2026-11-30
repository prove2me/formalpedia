-- Prove2me | Theorems.hex_87.hex_1a.Thm_Formalism_L2_Th1_B_GCob_ne_zero_of_law
-- name    : Formalism.L2.Th1.B.GCob.ne_zero_of_law
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:16:14.640154+00:00
-- url     : https://prove2.me/theorems/871ae18b-87ca-5222-aeae-1eb29a3e854c
-- title:
--   GCob: ne zero of law
-- statement:
--   The GCob construction uses the ne zero of law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/AtVariableWeierstrassDerivative.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/AtVariableWeierstrassDerivative.lean#L109-L114

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.GCob
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob)

theorem Formalism.L2.Th1.B.GCob.ne_zero_of_law {K : Type} [NormedField K] {F : MvPowerSeries (Fin 2) K}
    {l : PowerSeries K} (hL : LawLog F l) : l ≠ 0 := by sorry
