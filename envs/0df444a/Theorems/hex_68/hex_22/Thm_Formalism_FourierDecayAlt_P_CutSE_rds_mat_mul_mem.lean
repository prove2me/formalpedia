-- Prove2me | Theorems.hex_68.hex_22.Thm_Formalism_FourierDecayAlt_P_CutSE_rds_mat_mul_mem
-- name    : Formalism.FourierDecayAlt.P.CutSE.rds_mat_mul_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:56:41.285938+00:00
-- url     : https://prove2.me/theorems/6822de75-507b-5138-8591-73a3269ff12a
-- title:
--   Cut SE: rds mat mul mem
-- statement:
--   The Cut SE construction uses the rds mat mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentSpec.lean#L302-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDIdentSpec.lean#L302-L304

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {A : Type} [Ring A] [Algebra ℂ A] (S : Subalgebra ℂ A)

theorem Formalism.FourierDecayAlt.P.CutSE.rds_mat_mul_mem {M N : Matrix (Fin 2) (Fin 2) A} (hM : ∀ i j, M i j ∈ S) (hN : ∀ i j, N i j ∈ S) :
    ∀ i j, (M * N) i j ∈ S := by sorry
