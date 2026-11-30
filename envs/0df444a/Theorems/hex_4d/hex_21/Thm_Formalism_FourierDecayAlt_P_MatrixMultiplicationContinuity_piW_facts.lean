-- Prove2me | Theorems.hex_4d.hex_21.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_piW_facts
-- name    : Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.piW_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T15:49:29.941144+00:00
-- url     : https://prove2.me/theorems/4d21d985-82ab-4be1-ba18-3f6c3b30006a
-- title:
--   Matrix Multiplication Continuity: pi W facts
-- statement:
--   The Matrix Multiplication Continuity construction uses the pi W facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousMulMt.lean#L177-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ContinuousMulMt.lean#L177-L223

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_48.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_FrameInvMulVecNegativeVector
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]

theorem Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.piW_facts {z : Fin (2 * r + k + 1) → ℂ} {u : Fin k → ℝ} {π : Formalism.FourierDecayAlt.ThreeDimData.Mx k r → (Wp →L[ℂ] Wp)}
    (hT : 0 < Formalism.QuantumDeterminants.Tz k r z) (hπ : PI.UpqRep.IsHCTypeW k r z u π) :
    π 1 = 1 ∧ (∀ a ∈ Formalism.QuantumDeterminants.UWset k r z, ∀ b ∈ Formalism.QuantumDeterminants.UWset k r z, π (a * b) = (π a).comp (π b)) ∧
      (∀ h ∈ Formalism.QuantumDeterminants.UWset k r z, ∀ w, ‖π h w‖ = ‖w‖) ∧
      (∀ w, ContinuousOn (fun h => π h w) (Formalism.QuantumDeterminants.UWset k r z)) := by sorry
