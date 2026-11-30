-- Prove2me | Theorems.hex_a3.hex_c4.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_curveNorm
-- name    : Formalism.L2.Th1.D.CurveNormEndomorphisms.curveNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:42:36.920024+00:00
-- url     : https://prove2.me/theorems/a3c4219d-065a-5a98-929a-a1d649877af6
-- title:
--   Curve Norm Endomorphisms: curve Norm
-- statement:
--   The Curve Norm Endomorphisms construction uses the curve Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SecondLogDerivativeUnique.lean#L218-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SecondLogDerivativeUnique.lean#L218-L243

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg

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

theorem Formalism.L2.Th1.D.CurveNormEndomorphisms.curveNorm {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    (h2 : ‖(2 : K)‖ = 1) {g2 g3 : K} (s2 : K) (hg2 : ‖g2‖ ≤ 1) (hg3 : ‖g3‖ ≤ 1) {ι : Type}
    [Fintype ι] {neg : ι → ι} {xP yP : ι → K} {al albar : K}
    (hE : IsEndoCurve (shortW g2 g3) neg xP yP al) (hx : ∀ P, ‖xP P‖ ≤ 1) (hy : ∀ P, ‖yP P‖ ≤ 1)
    (hN : al * albar = (Fintype.card ι : K) + 1) (hal : ‖al‖ = 1)
    (hs : al * (al - albar) * s2 = ∑ P, xP P) :
    Simeq (PowerSeries.subst
        (Formalism.L2.Th1.C.mulBy (logSer (shortW g2 g3)) (expSer (shortW g2 g3)) al)
        (phCurve g2 g3 s2) : MvPowerSeries Unit K)
      (MvPowerSeries.C (al * albar) * phCurve g2 g3 s2) := by sorry
