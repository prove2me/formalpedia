-- Prove2me | Theorems.hex_6f.hex_5b.Thm_Formalism_FourierDecayAlt_P_NFx3_sum_mkPair
-- name    : Formalism.FourierDecayAlt.P.NFx3.sum_mkPair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:47:24.00393+00:00
-- url     : https://prove2.me/theorems/6f5b6c80-369a-5b59-9952-0816ac6e089f
-- title:
--   NFx3: sum mk Pair
-- statement:
--   The NFx3 construction uses the sum mk Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L494-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L494-L502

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

theorem Formalism.FourierDecayAlt.P.NFx3.sum_mkPair {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} (t : Finset ι) (a b : ι → Module.End ℂ V) :
    ∑ i ∈ t, Q.mkP (a i) (b i) = Q.mkP (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by sorry
