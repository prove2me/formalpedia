-- Prove2me | Theorems.hex_8f.hex_cd.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_kapJ_eq
-- name    : Formalism.FourierDecayAlt.P.LevelPointCoordinates.kapJ_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:20.272036+00:00
-- url     : https://prove2.me/theorems/8fcdd010-e547-5289-a729-6e867a68f69e
-- title:
--   Level Point Coordinates: kap J eq
-- statement:
--   The Level Point Coordinates construction uses the kap J eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadJOf.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadJOf.lean#L11-L11

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_5b.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q

theorem Formalism.FourierDecayAlt.P.LevelPointCoordinates.kapJ_eq (P : M.Par) (j : ℕ) : kapJ P j = levelZeroKernel P.k P.r j := by sorry
