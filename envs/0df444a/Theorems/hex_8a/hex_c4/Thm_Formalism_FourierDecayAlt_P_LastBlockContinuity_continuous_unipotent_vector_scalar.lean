-- Prove2me | Theorems.hex_8a.hex_c4.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_continuous_unipotent_vector_scalar
-- name    : Formalism.FourierDecayAlt.P.LastBlockContinuity.continuous_unipotent_vector_scalar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:55:19.353145+00:00
-- url     : https://prove2.me/theorems/8ac442c9-929d-5f29-9cdc-2a6c73009f37
-- title:
--   Last Block Continuity: continuous unipotent vector scalar
-- statement:
--   The Last Block Continuity construction uses the continuous unipotent vector scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousUnipotentVectorScalar.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousUnipotentVectorScalar.lean#L14-L19

import Definitions.hex_51.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PosCoreQ
import Definitions.hex_09.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousUnipotentVectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LastBlockContinuity
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.JCTx6 Formalism.FourierDecayAlt.P.JCTx6.Pos Formalism.FourierDecayAlt.P.PBE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.LastBlockContinuity.continuous_unipotent_vector_scalar (n : ℕ) (v : G.UT (n + 1) → ℂ) : Continuous (fun t : ℂ => Zv n t v) := by sorry
