-- Prove2me | Theorems.hex_64.hex_8c.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_mul__a8f5f4dd86bd
-- name    : P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_mul__a8f5f4dd86bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:39:06.973697+00:00
-- url     : https://prove2.me/theorems/648c5e6c-7833-5232-8e83-eaa643e3b5d6
-- title:
--   P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M mul  a8f5f4dd86bd: P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M mul  a8f5f4dd86bd
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M mul  a8f5f4dd86bd construction uses the P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M mul  a8f5f4dd86bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L181-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L181-L182

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {j : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_mul__a8f5f4dd86bd {k a b : ℕ} (h : a = b) (M N : B.Mat k a) : D.castM h (M * N) = D.castM h M * D.castM h N := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LevelPointCoordinates».«castM_mul'» := P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_mul__a8f5f4dd86bd
