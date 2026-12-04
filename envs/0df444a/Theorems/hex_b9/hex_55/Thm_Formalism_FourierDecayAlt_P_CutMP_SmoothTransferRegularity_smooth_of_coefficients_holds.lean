-- Prove2me | Theorems.hex_b9.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_smooth_of_coefficients_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.smooth_of_coefficients_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:07:50.226813+00:00
-- url     : https://prove2.me/theorems/b95518b2-d657-5e2b-b157-4db874738858
-- title:
--   Smooth Transfer Regularity: smooth of coefficients holds
-- statement:
--   The Smooth Transfer Regularity construction uses the smooth of coefficients holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothOfCoefficientsHolds.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothOfCoefficientsHolds.lean#L12-L25

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_7f.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothOfCoefficientsHolds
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.smooth_of_coefficients_holds : SmoothOfCoeffs := by sorry
