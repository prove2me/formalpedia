-- Prove2me | Theorems.hex_aa.hex_db.Thm_Formalism_FourierDecayAlt_P_NFx3_neg_mkPair
-- name    : Formalism.FourierDecayAlt.P.NFx3.neg_mkPair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:23.522118+00:00
-- url     : https://prove2.me/theorems/aadb58dc-4e8e-53cd-9947-dcb7d4443c91
-- title:
--   NFx3: neg mk Pair
-- statement:
--   The NFx3 construction uses the neg mk Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L508-L508
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L508-L508

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.NFx3.neg_mkPair (a b : Module.End ℂ V) : -Q.mkP a b = Q.mkP (-a) (-b) := by sorry
