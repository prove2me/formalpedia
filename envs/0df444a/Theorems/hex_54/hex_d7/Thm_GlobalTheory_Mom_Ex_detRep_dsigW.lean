-- Prove2me | Theorems.hex_54.hex_d7.Thm_GlobalTheory_Mom_Ex_detRep_dsigW
-- name    : GlobalTheory.Mom.Ex.detRep_dsigW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:48:01.761732+00:00
-- url     : https://prove2.me/theorems/54d7223f-39d2-4bdf-919e-f346f62d0e5c
-- title:
--   Ex: det Rep dsig W
-- statement:
--   The Ex construction uses the det Rep dsig W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L246-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SubsingletonIdxZero.lean#L246-L256

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
open GlobalTheory.Mom.Ex
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.Mom.Ex.detRep_dsigW (μ : Fin (2 * r + k + 1) → ℝ) (w : List (Mat k r)) :
    ∃ c : ℂ, ∀ v : ℂ, dsigW (k := k) (r := r) (H := ℂ) (detRep k r μ).σ w v = c * v := by sorry
