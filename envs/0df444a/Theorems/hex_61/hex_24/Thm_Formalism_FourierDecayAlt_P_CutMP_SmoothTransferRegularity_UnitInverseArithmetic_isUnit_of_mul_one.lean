-- Prove2me | Theorems.hex_61.hex_24.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_UnitInverseArithmetic_isUnit_of_mul_one
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic.isUnit_of_mul_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:51:16.146483+00:00
-- url     : https://prove2.me/theorems/6124617a-5ef2-5c81-a5f4-a676c64690ba
-- title:
--   Unit Inverse Arithmetic: is Unit of mul one
-- statement:
--   The Unit Inverse Arithmetic construction uses the is Unit of mul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean#L22-L23

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_d4.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic.isUnit_of_mul_one {A B : Matrix n n ℂ} (h : A * B = 1) : IsUnit A := by sorry
