-- Prove2me | Theorems.hex_c1.hex_24.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_nL_eq
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.nL_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:37:37.714696+00:00
-- url     : https://prove2.me/theorems/c124f455-cbcd-5741-a81c-1e266e4ff81b
-- title:
--   Level Point Coordinates: n L eq
-- statement:
--   The Level Point Coordinates construction uses the n L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L154-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L154-L154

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
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.nL_eq (hj : j + 1 ≤ r) (a : Fin j → ℂ) : nL k r j hj a = 1 + nN k r j hj a := by sorry
