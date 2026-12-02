-- Prove2me | Theorems.hex_a1.hex_66.Thm_UnitaryProducts_PaperProof_clock_profile_unit_interval
-- name    : UnitaryProducts.PaperProof.clock_profile_unit_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:09.059342+00:00
-- url     : https://prove2.me/theorems/a166e3ed-2184-507b-a550-3684d15c7aaf
-- title:
--   Paper Proof: clock profile unit interval
-- statement:
--   Theorem 4.2 residual computation: split `[k,k+1]` at its rounding switch. Translating
--   its two halves gives the positive and negative halves of the same profile.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L49-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCellIntegrals.lean#L49-L73

module
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.clock_profile_unit_interval (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t ↦ f (t - clock t)) volume k (k + 1) ∧
    (∫ t in (k : ℝ)..(k + 1), f (t - clock t)) =
      (∫ t in (k : ℝ)..(k + 1 / 2), f (t - k)) +
      (∫ t in ((k : ℝ) + 1 / 2)..(k + 1), f (t - k - 1)) ∧
    (∫ t in (k : ℝ)..(k + 1), f (t - clock t)) =
      ∫ u in (-(1 / 2) : ℝ)..(1 / 2), f u := by sorry
