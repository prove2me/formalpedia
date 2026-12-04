-- Prove2me | Theorems.hex_c1.hex_b8.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_single_eI_blk
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.single_eI_blk
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:02.610969+00:00
-- url     : https://prove2.me/theorems/c1b8cac0-14a8-5fd3-b60e-61a0ea3346d5
-- title:
--   Level Point Coordinates: single e I blk
-- statement:
--   The Level Point Coordinates construction uses the single e I blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L70-L80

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.single_eI_blk (hj : j + 1 ≤ r) (x y : Fin (j + 1)) :
    Matrix.single (eI k r ⟨x.val, by omega⟩) (eI k r ⟨y.val, by omega⟩) (1 : ℂ) =
      D.castM (by omega : j + 1 + (r - (j + 1)) = r) (U.blk3 (Matrix.single x y 1) 0 0 0 0 0 0 0 0) := by sorry
