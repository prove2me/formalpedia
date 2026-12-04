-- Prove2me | Theorems.hex_d6.hex_9d.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_apply
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:22:17.702194+00:00
-- url     : https://prove2.me/theorems/d69dd85d-55ef-56c4-a521-4b0a4b2c2dad
-- title:
--   Level Point Coordinates: zfull apply
-- statement:
--   The Level Point Coordinates construction uses the zfull apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/UpperMinorOfLevelPoint.lean#L16-L23

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_dc.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddingMapApplyFirstBlock
import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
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
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_apply (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (i l : Fin (j + 1)) :
    zfull Z τ i l = if h : i.val < j ∧ l.val < j then Z ⟨i.val, h.1⟩ ⟨l.val, h.2⟩
      else if i.val = j ∧ l.val = j then τ else 0 := by sorry
