-- Prove2me | Theorems.hex_a8.hex_ac.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_conjTranspose_inv
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_conjTranspose_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:31:44.892341+00:00
-- url     : https://prove2.me/theorems/a8acf159-2e6a-5c17-9dfa-62d1b730f710
-- title:
--   Level Point Coordinates: zfull conj Transpose inv
-- statement:
--   The Level Point Coordinates construction uses the zfull conj Transpose inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L54-L57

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
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_conjTranspose_inv {Z : Matrix (Fin j) (Fin j) ℂ} {τ : ℂ} (hZ : Z.det ≠ 0) (hτ : τ ≠ 0) :
    ((zfull Z τ)ᴴ)⁻¹ = zfull (Zᴴ)⁻¹ (star τ)⁻¹ := by sorry
