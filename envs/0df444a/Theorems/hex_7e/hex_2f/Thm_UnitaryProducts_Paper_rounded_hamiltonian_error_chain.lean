-- Prove2me | Theorems.hex_7e.hex_2f.Thm_UnitaryProducts_Paper_rounded_hamiltonian_error_chain
-- name    : UnitaryProducts.Paper.rounded_hamiltonian_error_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:21:50.501935+00:00
-- url     : https://prove2.me/theorems/7e2f874a-3fb8-537f-8e01-0078ff1b340f
-- title:
--   Paper: rounded hamiltonian error chain
-- statement:
--   Section 1, rounded Hamiltonian error (sec1-42): the pointwise estimate with its
--   intermediate distance factor, including the endpoint half-cells and rounding ties.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/RoundedClockQuarter.lean#L36-L55
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/RoundedClockQuarter.lean#L36-L55

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_f5.hex_7d.Def_UnitaryProducts_Prose_RoundedClockQuarter
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Set MeasureTheory Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitStepsProse
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.rounded_hamiltonian_error_chain {H Hd : ℝ → 𝕄} {N : ℕ}
    {h : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ h) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) N) :
    ‖H ((⌊t + 1 / 2⌋ : ℝ) / N) - H (t / N)‖ ≤
        h * |t - (⌊t + 1 / 2⌋ : ℝ)| / N ∧
      h * |t - (⌊t + 1 / 2⌋ : ℝ)| / N ≤ h / (2 * N) := by sorry
