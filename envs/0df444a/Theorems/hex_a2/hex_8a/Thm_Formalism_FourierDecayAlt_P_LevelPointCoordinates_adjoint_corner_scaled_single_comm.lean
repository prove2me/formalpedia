-- Prove2me | Theorems.hex_a2.hex_8a.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_adjoint_corner_scaled_single_comm
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.adjoint_corner_scaled_single_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:30:59.811816+00:00
-- url     : https://prove2.me/theorems/a28a6ead-0bad-56c3-a64b-869aef8c4846
-- title:
--   Level Point Coordinates: adjoint corner scaled single comm
-- statement:
--   The Level Point Coordinates construction uses the adjoint corner scaled single comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L330-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L330-L362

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

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.adjoint_corner_scaled_single_comm (Z : Matrix (Fin j) (Fin j) ℂ) (hZ : Z.det ≠ 0) (τ s : ℂ) (hτ : τ ≠ 0) (b : Fin j) :
    ((zfull Z τ)ᴴ)⁻¹ * G.wMat (j + 1) * (-(star s) • Matrix.single b.castSucc.rev (Fin.last j).rev (1 : ℂ)) =
      (-∑ c : Fin j, conj (s * τ * Z⁻¹ b c) • Matrix.single c.castSucc (Fin.last j) (1 : ℂ)) *
        (((zfull Z τ)ᴴ)⁻¹ * G.wMat (j + 1)) := by sorry
