-- Prove2me | Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
-- name    : Formalism.FourierDecayAlt.P.NFx4.NO.blk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:50:06.999922+00:00
-- url     : https://prove2.me/theorems/a317a29b-1364-44f2-b902-d8f160a2b56d
-- title:
--   NO: blk
-- statement:
--   The NO construction uses the blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1077-L1085
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1077-L1085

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

theorem Formalism.FourierDecayAlt.P.NFx4.NO.blk {c : ℂ} (hc : c ≠ 0) {Q1 Q2 T T22 W U B : R} (hE : Q1 * T * Q2 = c • B) (h22 : T22 * Q2 = 0)
    (hcomm : T * W = W * T + U * T22) (h1 : Q1 * W = W * Q1) (h2 : Q2 * W = W * Q2) : B * W = W * B := by sorry
