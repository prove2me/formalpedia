-- Prove2me | Theorems.hex_63.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_smul__6fc5c99835dc
-- name    : P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_smul__6fc5c99835dc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:29:43.197003+00:00
-- url     : https://prove2.me/theorems/63d633cf-d174-56f7-a882-0ec18aec1629
-- title:
--   P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M smul  6fc5c99835dc: P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M smul  6fc5c99835dc
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M smul  6fc5c99835dc construction uses the P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M smul  6fc5c99835dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L115-L116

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

theorem P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_smul__6fc5c99835dc {a b : ℕ} (h : a = b) (c : ℂ) (M : B.Mat k a) : D.castM h (c • M) = c • D.castM h M := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LevelPointCoordinates».«castM_smul'» := P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_smul__6fc5c99835dc
