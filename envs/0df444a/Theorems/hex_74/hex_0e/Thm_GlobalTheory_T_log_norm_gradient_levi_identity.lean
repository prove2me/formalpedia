-- Prove2me | Theorems.hex_74.hex_0e.Thm_GlobalTheory_T_log_norm_gradient_levi_identity
-- name    : GlobalTheory.T.log_norm_gradient_levi_identity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:14:31.476134+00:00
-- url     : https://prove2.me/theorems/740e6942-6cf3-57e5-86ab-2550cd8707c3
-- title:
--   T: log norm gradient levi identity
-- statement:
--   The T construction uses the log norm gradient levi identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormGradientLeviIdentityStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormGradientLeviIdentityStatement.lean#L8-L9

import Mathlib
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentity
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_03.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_norm_gradient_levi_identity : ∀ {e : ℕ} (h : (Fin e → ℂ) → ℂ) (Φ N : (Fin e → ℂ) → ℝ) (z w : Fin e → ℂ), AnalyticAt ℂ h z → h z ≠ 0 → ContDiffAt ℝ 2 Φ z → N =ᶠ[nhds z] (fun y => ‖h y‖ ^ 2 * Real.exp (-2 * Φ y)) → ((fderiv ℝ (fun y => Real.exp 1 - Real.log (N y)) z w) ^ 2 + (fderiv ℝ (fun y => Real.exp 1 - Real.log (N y)) z (Complex.I • w)) ^ 2) / 4 * N z = levi N z w + 2 * N z * levi Φ z w := by sorry
