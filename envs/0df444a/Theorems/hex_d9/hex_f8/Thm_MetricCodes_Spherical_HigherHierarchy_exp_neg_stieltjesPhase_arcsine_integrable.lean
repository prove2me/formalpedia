-- Prove2me | Theorems.hex_d9.hex_f8.Thm_MetricCodes_Spherical_HigherHierarchy_exp_neg_stieltjesPhase_arcsine_integrable
-- name    : MetricCodes.Spherical.HigherHierarchy.exp_neg_stieltjesPhase_arcsine_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:35.827193+00:00
-- url     : https://prove2.me/theorems/d9f86fe3-8d89-4a0c-8f42-d9c6879f7e02
-- title:
--   MetricCodes.Spherical.HigherHierarchy.exp_neg_stieltjesPhase_arcsine_integrable
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
open MetricCodes.Spherical.HigherHierarchy
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

theorem MetricCodes.Spherical.HigherHierarchy.exp_neg_stieltjesPhase_arcsine_integrable {r : ℕ}
    {a : Fin (r + 1) → ℝ} {b : Fin r → ℝ}
    (h : Interlacing a b) :
    Integrable (fun t : ℝ => Real.exp (-stieltjesPhase a b t))
      Entropy.arcsineMeasure := by sorry
