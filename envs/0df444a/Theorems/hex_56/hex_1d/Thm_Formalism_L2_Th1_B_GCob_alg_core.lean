-- Prove2me | Theorems.hex_56.hex_1d.Thm_Formalism_L2_Th1_B_GCob_alg_core
-- name    : Formalism.L2.Th1.B.GCob.alg_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:17:07.758958+00:00
-- url     : https://prove2.me/theorems/561dc2c0-3170-57b7-a5e2-a236c2771c81
-- title:
--   GCob: alg core
-- statement:
--   The GCob construction uses the alg core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/AtVariableWeierstrassDerivative.lean#L197-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/AtVariableWeierstrassDerivative.lean#L197-L220

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_41.hex_10.Thm_Formalism_ELL_RootExponentBounds_tb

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
variable {K : Type} [Field K] [CharZero K]

theorem Formalism.L2.Th1.B.GCob.alg_core {R : Type} [CommRing R] [NoZeroDivisors R] (h4' : (4 : R) ≠ 0)
    {a b c Wa Wb Va Vb ta tb ga gb WF gF Fv d : R}
    (E1 : 4 * Wa * Wb * d ^ 2 * WF = (Wa * Vb + Wb * Va) ^ 2)
    (Ha : a * Va = Wa * (2 * ta - c * a)) (Hb : b * Vb = Wb * (2 * tb - c * b))
    (Ga : Wa * ga = a ^ 2) (Gb : Wb * gb = b ^ 2) (GF : WF * gF = Fv ^ 2)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    gF * (b * ta + a * tb - c * a * b) ^ 2 = ga * gb * Fv ^ 2 * d ^ 2 := by sorry
