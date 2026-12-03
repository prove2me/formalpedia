-- Prove2me | Theorems.hex_bc.hex_ec.Thm_Formalism_FourierDecayAlt_P_MAx1_An_isUnit_of_ne
-- name    : Formalism.FourierDecayAlt.P.MAx1.An.isUnit_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:14:09.52688+00:00
-- url     : https://prove2.me/theorems/bcec541e-7dcf-564d-8f11-9417d4ce6d1d
-- title:
--   An: is Unit of ne
-- statement:
--   The An construction uses the is Unit of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5977-L5986
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CoordinateCommuteRaisingConstant.lean#L5977-L5986

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.An
open Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}

theorem Formalism.FourierDecayAlt.P.MAx1.An.isUnit_of_ne (f : SmQ r TT) (h : ∀ q, (f : Qp r TT → ℂ) q ≠ 0) : IsUnit f := by sorry
