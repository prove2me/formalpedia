-- Prove2me | Theorems.hex_90.hex_02.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_cast_eB_surj
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.cast_eB_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:29:44.002309+00:00
-- url     : https://prove2.me/theorems/9002ef7b-1bd9-527d-898f-2d41b6ec75bc
-- title:
--   Level Point Coordinates: cast e B surj
-- statement:
--   The Level Point Coordinates construction uses the cast e B surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L65-L68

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.cast_eB_surj (hj : j + 1 ≤ r) (p : Fin (2 * r + k + 1)) :
    ∃ P : U.Ix k (j + 1) (r - (j + 1)), p = Fin.cast (by omega) (U.eB k (j + 1) (r - (j + 1)) P) := by sorry
