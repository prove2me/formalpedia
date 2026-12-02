-- Prove2me | Theorems.hex_7a.hex_0a.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_EB_adj
-- name    : Formalism.FourierDecayAlt.P.Topx1.typ_EB_adj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:01:49.971419+00:00
-- url     : https://prove2.me/theorems/7a0aab38-9dd4-5eeb-833c-cb454f43e5ba
-- title:
--   Topx1: typ EB adj
-- statement:
--   The Topx1 construction uses the typ EB adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L244-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ParametersUPrimeForULower.lean#L244-L267

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_ab.hex_22.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}

theorem Formalism.FourierDecayAlt.P.Topx1.typ_EB_adj (hπ : IsCRepOn (UWset k r z) π) (hc : ContinuousOn π (UWset k r z))
    (hu : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖) {m : ℕ} {Bs : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hB : IsFrameOf k r [z] Bs) (a b : Fin m) (v v' : W) :
    inner ℂ (Qr.EB π Bs a b v) v' = inner ℂ v (Qr.EB π Bs b a v') := by sorry
