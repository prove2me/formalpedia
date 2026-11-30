-- Prove2me | Theorems.hex_71.hex_02.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_mul_bar
-- name    : Formalism.L2.Th1.D.CurveNormEndomorphisms.mul_bar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:08:55.392378+00:00
-- url     : https://prove2.me/theorems/71023212-0bc8-43dd-9207-4957ce6a82ac
-- title:
--   Curve Norm Endomorphisms: mul bar
-- statement:
--   The Curve Norm Endomorphisms construction uses the mul bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SecondLogDerivativeUnique.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SecondLogDerivativeUnique.lean#L120-L122

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms

theorem Formalism.L2.Th1.D.CurveNormEndomorphisms.mul_bar (d : ℕ) (m n : ℂ) :
    (m + n * omegaK d) * (m + n * (1 - omegaK d)) = m ^ 2 + m * n + n ^ 2 * ((1 + (d : ℂ)) / 4) := by sorry
