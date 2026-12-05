-- Prove2me | Theorems.hex_70.hex_b3.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sum__e246d54ce665
-- name    : P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sum__e246d54ce665
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:51:33.520143+00:00
-- url     : https://prove2.me/theorems/70b3b6eb-8fcc-53db-84b0-00e2aae7fb05
-- title:
--   P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M sum  e246d54ce665: P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M sum  e246d54ce665
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M sum  e246d54ce665 construction uses the P2 M Formalism Fourier Decay Alt P Level Point Coordinates cast M sum  e246d54ce665 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AdjointCornerScaledSingleComm.lean#L121-L124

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
variable {k j ρ : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sum__e246d54ce665 {a b : ℕ} (h : a = b) {ι : Type*} (s : Finset ι) (M : ι → B.Mat k a) :
    D.castM h (∑ i ∈ s, M i) = ∑ i ∈ s, D.castM h (M i) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LevelPointCoordinates».«castM_sum'» := P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sum__e246d54ce665
