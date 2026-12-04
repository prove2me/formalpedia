-- Prove2me | Theorems.hex_cf.hex_f3.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sub__0694ec1d5f22
-- name    : P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sub__0694ec1d5f22
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:37:53.184089+00:00
-- url     : https://prove2.me/theorems/cff3862d-2fab-5145-8311-4303bc8405d5
-- title:
--   P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M sub  0694ec1d5f22: P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M sub  0694ec1d5f22
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M sub  0694ec1d5f22 construction uses the P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M sub  0694ec1d5f22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L118-L119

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
variable {k j ρ : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sub__0694ec1d5f22 {a b : ℕ} (h : a = b) (M N : B.Mat k a) : D.castM h (M - N) = D.castM h M - D.castM h N := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LevelPointCoordinates».«castM_sub'» := P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sub__0694ec1d5f22
