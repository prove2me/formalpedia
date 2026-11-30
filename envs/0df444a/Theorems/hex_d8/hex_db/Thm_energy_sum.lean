-- Prove2me | Theorems.hex_d8.hex_db.Thm_energy_sum
-- name    : energy_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:18:49.850209+00:00
-- url     : https://prove2.me/theorems/d8dbb8dd-800b-558e-b789-8235f6044003
-- title:
--   energy sum: energy sum
-- statement:
--   The energy sum construction uses the energy sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L468-L497
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L468-L497

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem energy_sum {j : ℕ} {ψ : Fin j → ℂ → ℝ} (hψ : ∀ i, ψ i ∈ testFunctions (ball (0 : ℂ) 1))
    (c : Fin j → ℝ) :
    ∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ (fun y => ∑ i, c i * ψ i y) x‖ ^ 2 =
      ∑ i, ∑ l, c i * c l * gramE ψ i l := by sorry
