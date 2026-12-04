-- Prove2me | Theorems.hex_4b.hex_60.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hM_blk
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.hM_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:03.719785+00:00
-- url     : https://prove2.me/theorems/4b60eea6-f870-5d6d-9fe8-7e9b8fde66a3
-- title:
--   Level Point Coordinates: h M blk
-- statement:
--   The Level Point Coordinates construction uses the h M blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L140-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L140-L148

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.hM_blk (hj : j + 1 ≤ r) (x y : Fin (j + 1)) (s : ℂ) :
    hM k r j hj x y s = D.castM (by omega : j + 1 + (r - (j + 1)) = r)
      (U.blk3 (s • Matrix.single x y 1) 0 0 0 0 0 0 0 (-(star s) • Matrix.single y.rev x.rev 1)) := by sorry
