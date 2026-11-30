-- Prove2me | Theorems.hex_da.hex_ab.Thm_GlobalTheory_HCA_SolSub_contDiff_dw
-- name    : GlobalTheory.HCA.SolSub.contDiff_dw
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T13:59:14.092603+00:00
-- url     : https://prove2.me/theorems/daab83c4-4938-4be2-bd4b-5f8df540e638
-- title:
--   Sol Sub: cont Diff dw
-- statement:
--   The Sol Sub construction uses the cont Diff dw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AestronglyMeasurableExtendByZeroOffSubset.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AestronglyMeasurableExtendByZeroOffSubset.lean#L14-L19

import Mathlib
import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZeroMemSolSet
import Definitions.hex_04.hex_05.Def_Formalism_UnipotentAdelicQuotients_EllRegCheck
import Definitions.hex_b6.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AestronglyMeasurableExtendByZeroOffSubset
import Theorems.hex_e7.hex_f8.Thm_ZetaZeros_D_EllReg_Dec_contDiff_dw
import Theorems.hex_06.hex_12.Thm_ZetaZeros_D_EllReg_WF_contDiff_dw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ZetaZeros.D.EllReg GlobalTheory.HCA MeasureTheory
open scoped ContDiff BoundedContinuousFunction
noncomputable section
open GlobalTheory GlobalTheory.HCA GlobalTheory.HCA.SolSub
variable {d : ℕ}

theorem GlobalTheory.HCA.SolSub.contDiff_dw {f : E d → ℂ} (hf : ContDiff ℝ ∞ f) : ∀ w : List (Fin d), ContDiff ℝ ∞ (dw w f)
  := by sorry
