-- Prove2me | Theorems.hex_d6.hex_2b.Thm_GlobalTheory_GaussMean_Trunc_norm_term_le
-- name    : GlobalTheory.GaussMean.Trunc.norm_term_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:41:06.877983+00:00
-- url     : https://prove2.me/theorems/d62b683c-d371-5dd5-9f02-b4b6b3cdef54
-- title:
--   Trunc: norm term le
-- statement:
--   The Trunc construction uses the norm term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L66-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L66-L73

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
include h0 h1

theorem GlobalTheory.GaussMean.Trunc.norm_term_le {n : ℕ} (y : Fin n → ℂ) (r : ℝ) :
    ‖prodFun g y * (Set.Ioi (0 : ℝ)).indicator g r‖ ≤ gauss y := by sorry
