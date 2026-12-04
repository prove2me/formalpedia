-- Prove2me | Theorems.hex_a1.hex_bb.Thm_Formalism_FourierDecayAlt_P_ParameterFamilyAlgebra_hasDerivAt_right_derivative_curve
-- name    : Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.hasDerivAt_right_derivative_curve
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:23.30346+00:00
-- url     : https://prove2.me/theorems/a1bb6274-0857-5346-9d08-ed11ab264946
-- title:
--   Parameter Family Algebra: has Deriv At right derivative curve
-- statement:
--   The Parameter Family Algebra construction uses the has Deriv At right derivative curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasDerivAtRightDerivativeCurve.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasDerivAtRightDerivativeCurve.lean#L96-L108

import Definitions.hex_ff.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothGConst
import Definitions.hex_f7.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtRightDerivativeCurve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Par : Type} [NormedAddCommGroup Par] [NormedSpace ℝ Par] [FiniteDimensional ℝ Par]

theorem Formalism.FourierDecayAlt.P.ParameterFamilyAlgebra.hasDerivAt_right_derivative_curve {X : Q.Mx k ρ} (hX : Formalism.FourierDecayAlt.P.Qx3.LieLev (Fin.last ρ) X) {U₀ : Set (Par × Mt k ρ)}
    {f : Par → Q.Mx k ρ → E} (hf : PBI.ParFam k ρ U₀ (fun q => f q.1 (Matrix.of q.2))) (Z : Par) (y : Mt k ρ)
    (s : ℝ) (hq : (Z, cur X y s) ∈ U₀) (hG : Matrix.of (cur X y s) ∈ Q.Glev k ρ (Fin.last ρ)) :
    HasDerivAt (fun t : ℝ => f Z (Matrix.of (cur X y t))) (RdV X (f Z) (Matrix.of (cur X y s))) s := by sorry
