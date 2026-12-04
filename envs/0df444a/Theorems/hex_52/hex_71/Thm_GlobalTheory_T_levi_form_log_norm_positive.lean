-- Prove2me | Theorems.hex_52.hex_71.Thm_GlobalTheory_T_levi_form_log_norm_positive
-- name    : GlobalTheory.T.levi_form_log_norm_positive
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:36:43.865098+00:00
-- url     : https://prove2.me/theorems/5271ea8c-0a4a-53d2-8380-18930eddca6b
-- title:
--   T: levi form log norm positive
-- statement:
--   The T construction uses the levi form log norm positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogNormPositiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogNormPositiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositive
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_5a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogNormPositiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.levi_form_log_norm_positive : ∀ (n N : ℕ) (G : (Fin n → ℂ) → Fin N → ℂ) (z : Fin n → ℂ), (∀ i, AnalyticAt ℂ (fun y => G y i) z) → G z ≠ 0 → ∀ w : Fin n → ℂ, fderiv ℂ G z w ∉ Submodule.span ℂ {G z} → 0 < levi (fun y => (1 / 2 : ℝ) * Real.log (∑ i, ‖G y i‖ ^ 2)) z w := by sorry
