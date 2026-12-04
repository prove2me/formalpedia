-- Prove2me | Theorems.hex_54.hex_01.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_LagrangeInterpolation_lagrangePoly_eval_eq_zero_of_mem
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation.lagrangePoly_eval_eq_zero_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:46:06.845286+00:00
-- url     : https://prove2.me/theorems/54019bbc-caad-5c08-889c-aec3db1f2222
-- title:
--   Lagrange Interpolation: lagrange Poly eval eq zero of mem
-- statement:
--   The Lagrange Interpolation construction uses the lagrange Poly eval eq zero of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoLagrange.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoLagrange.lean#L30-L33

import Definitions.hex_c3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
import Definitions.hex_aa.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoLagrange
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

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation.lagrangePoly_eval_eq_zero_of_mem {ι κ : Type*} (c : ι → ℂ) (d : κ → ℂ) (bad : ι → Finset κ) {ρ : ι} {σ : κ}
    (hb : σ ∈ bad ρ) : (lagP c d bad ρ).eval (d σ) = 0 := by sorry
