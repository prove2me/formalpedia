-- Prove2me | Theorems.hex_be.hex_bc.Thm_GlobalTheory_frame_exists_and_vector_eq_smul_translate
-- name    : GlobalTheory.frame_exists_and_vector_eq_smul_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:02:14.034043+00:00
-- url     : https://prove2.me/theorems/bebcd9b4-8bc6-5376-afe1-89aeb9514681
-- title:
--   Global Theory: frame exists and vector eq smul translate
-- statement:
--   The Global Theory construction uses the frame exists and vector eq smul translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameExistsAndVectorEqSmulTranslate.lean#L189-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FrameExistsAndVectorEqSmulTranslate.lean#L189-L259

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUnitaryWFrameToFrame
import Definitions.hex_3a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameExistsAndVectorEqSmulTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open GlobalTheory
open Formalism.FourierDecayAlt.P
open Matrix

theorem GlobalTheory.frame_exists_and_vector_eq_smul_translate :
    ∀ (n r : ℕ) (z : (Fin (2 * r + (n + 1) + 1) → ℂ)), _root_.Formalism.QuantumDeterminants.inWb (n + 1) r z → 0 < _root_.Formalism.QuantumDeterminants.Tz (n + 1) r z →
      (∃ B : Fin (n + 1) → (Fin (2 * r + (n + 1) + 1) → ℂ), _root_.Formalism.FourierDecayAlt.Q.IsFrameOf (n + 1) r [z] B) ∧
      ∀ B : Fin (n + 1) → (Fin (2 * r + (n + 1) + 1) → ℂ), _root_.Formalism.FourierDecayAlt.Q.IsFrameOf (n + 1) r [z] B →
        ∀ w, _root_.Formalism.QuantumDeterminants.inWb (n + 1) r w → _root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk (n + 1) r) w z = 0 →
          ∃ (t : ℝ), ∃ h ∈ _root_.Formalism.QuantumDeterminants.UWset (n + 1) r z, 0 ≤ t ∧ (_root_.Formalism.QuantumDeterminants.herm (_root_.Formalism.QuantumDeterminants.Hpk (n + 1) r) w w).re = t ^ 2 ∧
            w = (t : ℂ) • (h *ᵥ B (Fin.last n)) := by sorry
