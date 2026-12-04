-- Prove2me | Theorems.hex_7f.hex_95.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_nd_deriv_smul_const
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nd_deriv_smul_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:44:22.70357+00:00
-- url     : https://prove2.me/theorems/7f955c6a-4530-5b04-9766-6dd12b2ad01f
-- title:
--   Smooth Transfer Regularity: nd deriv smul const
-- statement:
--   The Smooth Transfer Regularity construction uses the nd deriv smul const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentDerivative.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NilpotentDerivative.lean#L12-L31

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_6b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentDerivative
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nd_deriv_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : ℝ → ℂ) (v : E) :
    deriv (fun t => φ t • v) 0 = deriv φ 0 • v := by sorry
