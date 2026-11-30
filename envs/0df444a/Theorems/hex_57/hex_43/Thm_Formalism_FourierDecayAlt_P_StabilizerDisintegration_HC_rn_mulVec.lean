-- Prove2me | Theorems.hex_57.hex_43.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_HC_rn_mulVec
-- name    : Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.rn_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:59:14.715058+00:00
-- url     : https://prove2.me/theorems/5743117b-a5a5-5351-ad51-f251466610b0
-- title:
--   HC: rn mul Vec
-- statement:
--   The HC construction uses the rn mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormRankZeroApply.lean#L109-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormRankZeroApply.lean#L109-L120

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux2
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.StabilizerDisintegration.HC.rn_mulVec (x : RC k r 0) {y : Fin (2 * r + k + 1) → ℂ} (hy : inWb k r y) :
    (∀ a, (Rn k r 0 x *ᵥ y) (eB k r 0 (Sum.inl (Sum.inl a))) = (a12 x *ᵥ yb y) a) ∧
    (∀ v, (Rn k r 0 x *ᵥ y) (eB k r 0 (Sum.inl (Sum.inr v))) = yb y v) ∧
    (∀ a, (Rn k r 0 x *ᵥ y) (eB k r 0 (Sum.inr a)) = 0) := by sorry
