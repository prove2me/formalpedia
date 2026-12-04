-- Prove2me | Theorems.hex_cb.hex_72.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_parOK_tL
-- name    : Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parOK_tL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:56:19.04146+00:00
-- url     : https://prove2.me/theorems/cb721d7d-a7d5-5ca9-8444-180f1882600d
-- title:
--   Parameter Family Algebra: par OK t L
-- statement:
--   The Parameter Family Algebra construction uses the par OK t L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothGOfSf.lean#L83-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmoothGOfSf.lean#L83-L98

import Definitions.hex_f7.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtRightDerivativeCurve
import Definitions.hex_f6.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGOfSf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.parOK_tL (z z' : Fin (2 * ρ + k + 1) → ℂ) (Y : ℂ) (p q : Fin 2) :
    ParOK k ρ (E := E) (tL k ρ z z' (Fin.last ρ) Y p q) := by sorry
