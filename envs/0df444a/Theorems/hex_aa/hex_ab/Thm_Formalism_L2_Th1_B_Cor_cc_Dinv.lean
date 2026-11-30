-- Prove2me | Theorems.hex_aa.hex_ab.Thm_Formalism_L2_Th1_B_Cor_cc_Dinv
-- name    : Formalism.L2.Th1.B.Cor.cc_Dinv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T21:27:16.295801+00:00
-- url     : https://prove2.me/theorems/aaabbad9-1147-48a0-a122-05be4fd994af
-- title:
--   Cor: cc Dinv
-- statement:
--   The Cor construction uses the cc Dinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/SigmaOneCocycleShifted.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/SigmaOneCocycleShifted.lean#L22-L31

import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_80.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementC
import Definitions.hex_79.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_SigmaOneCocycleShifted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Cor
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)

theorem Formalism.L2.Th1.B.Cor.cc_Dinv {K : Type} [Field K] [CharZero K] (l f : PowerSeries K)
    (h1 : PowerSeries.coeff 1 l = 1) :
    PowerSeries.constantCoeff (Dinv l f) = PowerSeries.coeff 1 f := by sorry
