-- Prove2me | Theorems.hex_6d.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_ctw_pdc_perm
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_pdc_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:17.259213+00:00
-- url     : https://prove2.me/theorems/6da4808e-01d9-5d79-8fac-7e00c2ab1f0b
-- title:
--   Smooth Transfer Regularity: ctw pdc perm
-- statement:
--   The Smooth Transfer Regularity construction uses the ctw pdc perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L49-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L49-L70

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Mathlib
import Definitions.hex_a3.hex_51.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ClassicalToWeakSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open MeasureTheory
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
variable {d : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_pdc_perm {U : Set (Fin d → ℝ)} (hU : IsOpen U) {l₁ l₂ : List (Fin d)} (hp : l₁.Perm l₂) :
    ∀ (n : ℕ) (f : (Fin d → ℝ) → ℂ), ContDiffOn ℝ n f U → l₁.length ≤ n →
      Set.EqOn (pdc l₁ f) (pdc l₂ f) U := by sorry
