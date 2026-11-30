-- Prove2me | Theorems.hex_5a.hex_2a.Thm_GlobalTheory_T_besselUnitary_haar_transport_diagonal
-- name    : GlobalTheory.T.besselUnitary_haar_transport_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:18:10.585895+00:00
-- url     : https://prove2.me/theorems/5a2aaf16-950a-5b81-8ded-3f5f8a23cace
-- title:
--   T: bessel Unitary haar transport diagonal
-- statement:
--   The T construction uses the bessel Unitary haar transport diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnitaryHaarTransportDiagonalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselUnitaryHaarTransportDiagonalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnitaryHaarTransportDiagonal
import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_cf.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselUnitaryHaarTransportDiagonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.besselUnitary_haar_transport_diagonal : ∀ (k r : ℕ) (μG : Measure (Mt k r)) (ε : Fin (2 * r + k + 1) → Bool) (P : Mat k r), IsHaarOn (GG k r) μG → IsUnit P.det → Pᴴ * Formalism.REAL.Jm ε * P = Hpk k r → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ φ : Mt k r → ℝ≥0∞, Measurable φ → ∫⁻ y, φ (Matrix.of.symm (P⁻¹ * umat y * P)) ∂(Formalism.REAL.muG ε) = c * ∫⁻ x, φ x ∂μG := by sorry
