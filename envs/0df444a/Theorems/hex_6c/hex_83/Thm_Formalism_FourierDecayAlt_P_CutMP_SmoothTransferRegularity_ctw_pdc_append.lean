-- Prove2me | Theorems.hex_6c.hex_83.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_ctw_pdc_append
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_pdc_append
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:23:17.715877+00:00
-- url     : https://prove2.me/theorems/6c836c53-e209-574b-a920-4f0e57d8644e
-- title:
--   Smooth Transfer Regularity: ctw pdc append
-- statement:
--   The Smooth Transfer Regularity construction uses the ctw pdc append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ClassicalToWeakSolution.lean#L15-L19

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ctw_pdc_append (l₁ l₂ : List (Fin d)) (f : (Fin d → ℝ) → ℂ) :
    pdc (l₁ ++ l₂) f = pdc l₁ (pdc l₂ f) := by sorry
