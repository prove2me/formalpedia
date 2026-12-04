-- Prove2me | Theorems.hex_b1.hex_13.Thm_Formalism_FourierDecayAlt_P_pb_chartSmooth
-- name    : Formalism.FourierDecayAlt.P.pb_chartSmooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:27:04.022782+00:00
-- url     : https://prove2.me/theorems/b113a4af-5d8f-550d-8401-7863f5eee138
-- title:
--   P: pb chart Smooth
-- statement:
--   The P construction uses the pb chart Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L333-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsOpenDetBottomLeftNeZero.lean#L333-L347

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U

theorem Formalism.FourierDecayAlt.P.pb_chartSmooth (k j ρ : ℕ) :
    ∃ φ : Mt k (j + ρ) → (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ),
      IsOpen {y : Mt k (j + ρ) | DjU k j ρ (Matrix.of y) ≠ 0} ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ {y | DjU k j ρ (Matrix.of y) ≠ 0} ∧
      ∀ g ∈ B.GV k (j + ρ), DjU k j ρ g ≠ 0 →
        (Matrix.of (φ (Matrix.of.symm g)).2.1).det ≠ 0 ∧ Matrix.of (φ (Matrix.of.symm g)).2.2 ∈ B.GV k ρ ∧
        g = (Rn k j ρ (φ (Matrix.of.symm g)).1.1)⁻¹ *
          mMap k j ρ (Matrix.of (φ (Matrix.of.symm g)).2.1) (Matrix.of (φ (Matrix.of.symm g)).2.2) *
          Rn k j ρ (φ (Matrix.of.symm g)).1.2 := by sorry
