-- Prove2me | Theorems.hex_65.hex_2a.Thm_Formalism_FourierDecayAlt_P_Qx7_rtt_entry
-- name    : Formalism.FourierDecayAlt.P.Qx7.rtt_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:30:16.162256+00:00
-- url     : https://prove2.me/theorems/652abd5a-801a-4d8f-b286-adb600fbce97
-- title:
--   Qx7: rtt entry
-- statement:
--   The Qx7 construction uses the rtt entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean#L21-L28

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.Qx7.rtt_entry (QQ : ℂ → Matrix (Fin 2) (Fin 2) A) (h : Formalism.FourierDecayAlt.W.IsRTT QQ) (Y Y' : ℂ) (a b c d : Fin 2) :
    (Y' - Y) • (QQ Y' a b * QQ Y c d - QQ Y c d * QQ Y' a b) =
      QQ Y' c b * QQ Y a d - QQ Y c b * QQ Y' a d := by sorry
