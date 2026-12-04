-- Prove2me | Theorems.hex_65.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_ctw_ibp
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_ibp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:28:55.536777+00:00
-- url     : https://prove2.me/theorems/653cbe2f-ac03-586c-aedf-8e85e13e1a6d
-- title:
--   Smooth Transfer Regularity: ctw ibp
-- statement:
--   The Smooth Transfer Regularity construction uses the ctw ibp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L107-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L107-L138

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_ibp {U : Set (Fin d → ℝ)} (hU : IsOpen U) (l : List (Fin d)) :
    ∀ (n : ℕ) (f ψ : (Fin d → ℝ) → ℂ), ContDiffOn ℝ n f U → l.length ≤ n → ContDiff ℝ ∞ ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x, f x * pdc l ψ x = (-1 : ℂ) ^ l.length * ∫ x, pdc l.reverse f x * ψ x := by sorry
