-- Prove2me | Theorems.hex_b7.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_LagrangeInterpolation_eval_qP
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation.eval_qP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:45:41.529291+00:00
-- url     : https://prove2.me/theorems/b7d9e14d-0230-5f98-82b3-aeec1ce58e4f
-- title:
--   Lagrange Interpolation: eval q P
-- statement:
--   The Lagrange Interpolation construction uses the eval q P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoLagrange.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoLagrange.lean#L46-L48

import Definitions.hex_c3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
import Definitions.hex_aa.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoLagrange
import Theorems.hex_ac.hex_59.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_eval_qP
import Theorems.hex_bc.hex_7c.Thm_Formalism_FourierDecayAlt_P_Mx5_eval_qP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation.eval_qP (P : M.Par) (ρ : M.Ty P) (Y : ℂ) : (qP P ρ).eval Y = M.xC P ρ Y := by sorry
