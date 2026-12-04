-- Prove2me | Theorems.hex_6c.hex_28.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_lower_minor_of_level_point
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.lower_minor_of_level_point
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:24:53.135623+00:00
-- url     : https://prove2.me/theorems/6c287e80-3f77-514d-b55a-1c9c0e39ba45
-- title:
--   Level Point Coordinates: lower minor of level point
-- statement:
--   The Level Point Coordinates construction uses the lower minor of level point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean#L61-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean#L61-L81

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_dc.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMapApplyFirstBlock
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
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
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.lower_minor_of_level_point (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} {τ : ℂ} (hZ : Z.det ≠ 0) (hτ : τ ≠ 0)
    {γ : B.Mat k (r - (j + 1))} (hγ : γ ∈ B.GV k (r - (j + 1)))
    (a' : Fin r) (q : Fin (2 * r + k + 1)) (ha' : a'.val < j + 1) :
    PBG.y0 (x0 k r j hj Z τ γ) a' q =
      if hq : r + k < q.val ∧ 2 * r + k - q.val < j + 1 then
        star (zfull Z τ ⟨a'.val, ha'⟩ ⟨2 * r + k - q.val, hq.2⟩) else 0 := by sorry
