-- Prove2me | Theorems.hex_ce.hex_46.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_diag
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:01:17.73632+00:00
-- url     : https://prove2.me/theorems/ce468904-a5f1-4eee-886b-8d45a8314daa
-- title:
--   NO: diag
-- statement:
--   The NO construction uses the diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1087-L1109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1087-L1109

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {R : Type} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [NoZeroSMulDivisors ℂ R]

theorem Formalism.FourierDecayAlt.P.NFx4.NO.diag {c : ℂ} (hc : c ≠ 0) {Pp T T22 W U G L Gi : R} (hE : Pp * T * Pp = c • (G * L * Pp))
    (h22 : Pp * T22 * Pp = c • (G * Pp)) (hcomm : T * W = W * T + U * T22) (hPW : Pp * W = W * Pp)
    (hPU : Pp * U = U * Pp) (hGW : G * W = W * G) (hGU : G * U = U * G) (hGi : Gi * G = 1) :
    (L * W - W * L) * Pp = U * Pp := by sorry
