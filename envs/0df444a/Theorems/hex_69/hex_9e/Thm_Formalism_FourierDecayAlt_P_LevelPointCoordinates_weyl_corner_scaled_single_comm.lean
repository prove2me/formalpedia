-- Prove2me | Theorems.hex_69.hex_9e.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_weyl_corner_scaled_single_comm
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.weyl_corner_scaled_single_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:34:22.980997+00:00
-- url     : https://prove2.me/theorems/699efb2f-517b-55f6-bf5a-d7c3cbe69278
-- title:
--   Level Point Coordinates: weyl corner scaled single comm
-- statement:
--   The Level Point Coordinates construction uses the weyl corner scaled single comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L295-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L295-L328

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.weyl_corner_scaled_single_comm (Z : Matrix (Fin j) (Fin j) ℂ) (hZ : Z.det ≠ 0) (τ s : ℂ) (b : Fin j) :
    G.wMat (j + 1) * zfull Z τ * (s • Matrix.single (Fin.last j) b.castSucc (1 : ℂ)) =
      (∑ c : Fin j, (s * τ * Z⁻¹ b c) • Matrix.single (Fin.last j).rev c.castSucc.rev (1 : ℂ)) *
        (G.wMat (j + 1) * zfull Z τ) := by sorry
