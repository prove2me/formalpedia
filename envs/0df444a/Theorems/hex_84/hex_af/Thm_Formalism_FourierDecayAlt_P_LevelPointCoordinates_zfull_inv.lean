-- Prove2me | Theorems.hex_84.hex_af.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_inv
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:33:51.1977+00:00
-- url     : https://prove2.me/theorems/84afd3fe-93e5-550a-a939-af58101fb63e
-- title:
--   Level Point Coordinates: zfull inv
-- statement:
--   The Level Point Coordinates construction uses the zfull inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L49-L52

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
variable {j : ℕ}

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_inv {Z : Matrix (Fin j) (Fin j) ℂ} {τ : ℂ} (hZ : Z.det ≠ 0) (hτ : τ ≠ 0) :
    (zfull Z τ)⁻¹ = zfull Z⁻¹ τ⁻¹ := by sorry
