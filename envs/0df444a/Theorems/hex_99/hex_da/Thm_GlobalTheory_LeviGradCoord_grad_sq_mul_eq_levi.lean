-- Prove2me | Theorems.hex_99.hex_da.Thm_GlobalTheory_LeviGradCoord_grad_sq_mul_eq_levi
-- name    : GlobalTheory.LeviGradCoord.grad_sq_mul_eq_levi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:10:20.126084+00:00
-- url     : https://prove2.me/theorems/99da29f6-1642-5430-90cb-27fe7b20006f
-- title:
--   Levi Grad Coord: grad sq mul eq levi
-- statement:
--   The Levi Grad Coord construction uses the grad sq mul eq levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormGradientLeviIdentity.lean#L12-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogNormGradientLeviIdentity.lean#L12-L50

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_41.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentity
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
noncomputable section
open GlobalTheory GlobalTheory.LeviGradCoord

theorem GlobalTheory.LeviGradCoord.grad_sq_mul_eq_levi : ∀ {e : ℕ} (h : (Fin e → ℂ) → ℂ) (Φ N : (Fin e → ℂ) → ℝ) (z w : Fin e → ℂ),
    AnalyticAt ℂ h z → h z ≠ 0 → ContDiffAt ℝ 2 Φ z →
    N =ᶠ[nhds z] (fun y => ‖h y‖ ^ 2 * Real.exp (-2 * Φ y)) →
    ((fderiv ℝ (fun y => Real.exp 1 - Real.log (N y)) z w) ^ 2 +
      (fderiv ℝ (fun y => Real.exp 1 - Real.log (N y)) z (Complex.I • w)) ^ 2) / 4 * N z =
      levi N z w + 2 * N z * levi Φ z w := by sorry
