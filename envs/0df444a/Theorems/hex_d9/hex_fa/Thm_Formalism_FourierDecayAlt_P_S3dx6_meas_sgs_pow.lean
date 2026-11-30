-- Prove2me | Theorems.hex_d9.hex_fa.Thm_Formalism_FourierDecayAlt_P_S3dx6_meas_sgs_pow
-- name    : Formalism.FourierDecayAlt.P.S3dx6.meas_sgs_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:00:02.700055+00:00
-- url     : https://prove2.me/theorems/d9fa8845-7bca-564d-84e2-c8e00fe2806e
-- title:
--   S3dx6: meas sgs pow
-- statement:
--   The S3dx6 construction uses the meas sgs pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasSgsPow.lean#L108-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MeasSgsPow.lean#L108-L123

import Definitions.hex_fc.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralAdjoint
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_14.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasSgsPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.S3dx6.meas_sgs_pow (γ : Mx k r) (b : ℝ) : Measurable fun p : B.SS k r => B.gN (B.sgs p γ) ^ (-b) := by sorry
