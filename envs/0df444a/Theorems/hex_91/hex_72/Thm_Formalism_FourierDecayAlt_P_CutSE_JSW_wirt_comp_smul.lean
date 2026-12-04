-- Prove2me | Theorems.hex_91.hex_72.Thm_Formalism_FourierDecayAlt_P_CutSE_JSW_wirt_comp_smul
-- name    : Formalism.FourierDecayAlt.P.CutSE.JSW.wirt_comp_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:07:44.417668+00:00
-- url     : https://prove2.me/theorems/91727c5e-a6be-51bc-9d7e-8eedf9e41080
-- title:
--   JSW: wirt comp smul
-- statement:
--   The JSW construction uses the wirt comp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L84-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEJSWordNF.lean#L84-L101

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.JSW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.CutSE.JSW.wirt_comp_smul (l : Fin m) (φ : ℂ → ℂ) (v : (Fin m → ℂ) → E) (c : Fin m → ℂ)
    (hφ : DifferentiableAt ℝ φ (c l)) (hv : DifferentiableAt ℝ v c) :
    Formalism.QuantumDeterminants.wirt l (fun c' => φ (c' l) • v c') c = φ (c l) • Formalism.QuantumDeterminants.wirt l v c + NF.dZ φ (c l) • v c ∧
      Formalism.QuantumDeterminants.wirtBar l (fun c' => φ (c' l) • v c') c = φ (c l) • Formalism.QuantumDeterminants.wirtBar l v c + NF.dZb φ (c l) • v c := by sorry
