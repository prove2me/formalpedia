-- Prove2me | Theorems.hex_a8.hex_6e.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_UnitInverseArithmetic_bwd
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic.bwd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:51:33.709291+00:00
-- url     : https://prove2.me/theorems/a86e8b20-da9e-59b0-ab7e-240ce142a9a3
-- title:
--   Unit Inverse Arithmetic: bwd
-- statement:
--   The Unit Inverse Arithmetic construction uses the bwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean#L71-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CayleyAlgebraicHolds.lean#L71-L107

import Definitions.hex_83.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightTypeAction0
import Definitions.hex_d4.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CayleyAlgebraicHolds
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
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.UnitInverseArithmetic.bwd {H g : Matrix n n ℂ} (hg : gᴴ * H * g = H) (hu : IsUnit (g + 1)) :
    ((g - 1) * (g + 1)⁻¹)ᴴ * H + H * ((g - 1) * (g + 1)⁻¹) = 0 ∧ IsUnit (1 - (g - 1) * (g + 1)⁻¹) ∧
      (1 + (g - 1) * (g + 1)⁻¹) * (1 - (g - 1) * (g + 1)⁻¹)⁻¹ = g := by sorry
