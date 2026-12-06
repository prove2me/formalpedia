-- Prove2me | Theorems.hex_7b.hex_d5.Thm_GlobalTheory_T_sobolev_inequality_at_identity_besselModelUnitaryGroup
-- name    : GlobalTheory.T.sobolev_inequality_at_identity_besselModelUnitaryGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:36:07.490851+00:00
-- url     : https://prove2.me/theorems/7bd53e20-2013-549a-8b84-f84fed2e70d5
-- title:
--   T: sobolev inequality at identity bessel Model Unitary Group
-- statement:
--   The T construction uses the sobolev inequality at identity bessel Model Unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevInequalityAtIdentityBesselModelUnitaryGroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SobolevInequalityAtIdentityBesselModelUnitaryGroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_fe.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevInequalityAtIdentityBesselModelUnitaryGro
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevInequalityAtIdentityBesselModelUnitaryGroStatement
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sobolev_inequality_at_identity_besselModelUnitaryGroup : ∀ (k r : ℕ) (μG : Measure (Mt k r)), IsHaarOn (GG k r) μG → ∃ (C : ℝ) (Ws : List (List (Mat k r))) (K₀ : Set (Mt k r)), IsCompact K₀ ∧ (∀ ws ∈ Ws, ∀ X ∈ ws, InLieHpk k r X) ∧ ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : Mat k r → B), SmoothOnH (Hpk k r) f → ‖f 1‖ ^ 2 ≤ C * (Ws.map fun ws => ∫ x in K₀, ‖rdWord ws f (Matrix.of x)‖ ^ 2 ∂μG).sum := by sorry
