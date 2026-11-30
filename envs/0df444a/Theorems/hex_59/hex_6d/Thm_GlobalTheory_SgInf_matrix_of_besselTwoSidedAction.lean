-- Prove2me | Theorems.hex_59.hex_6d.Thm_GlobalTheory_SgInf_matrix_of_besselTwoSidedAction
-- name    : GlobalTheory.SgInf.matrix_of_besselTwoSidedAction
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:59:36.643382+00:00
-- url     : https://prove2.me/theorems/596dda47-59b8-465f-8b3a-dff969ecaabc
-- title:
--   Sg Inf: matrix of bessel Two Sided Action
-- statement:
--   The Sg Inf construction uses the matrix of bessel Two Sided Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MatrixOfBesselTwoSidedAction.lean#L157-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/MatrixOfBesselTwoSidedAction.lean#L157-L158

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
variable {k r : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem GlobalTheory.SgInf.matrix_of_besselTwoSidedAction (γ : Mat k r) (p : Mt k r × Mt k r) :
    (Matrix.of (act2 γ p) : Mat k r) = Matrix.of p.1 * γ * Matrix.of (invM p.2) := by sorry
