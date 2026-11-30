-- Prove2me | Theorems.hex_6f.hex_dc.Thm_Formalism_FourierDecayAlt_P_NFx3_aeval_commute
-- name    : Formalism.FourierDecayAlt.P.NFx3.aeval_commute
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:49:16.885685+00:00
-- url     : https://prove2.me/theorems/6fdca834-dd90-4cae-b54f-3154186da66d
-- title:
--   NFx3: aeval commute
-- statement:
--   The NFx3 construction uses the aeval commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L209-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L209-L215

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF

theorem Formalism.FourierDecayAlt.P.NFx3.aeval_commute {A : Type*} [Ring A] [Algebra ℂ A] {T y : A} (h : Commute T y) (p : ℂ[X]) :
    Commute (aeval T p) y := by sorry
