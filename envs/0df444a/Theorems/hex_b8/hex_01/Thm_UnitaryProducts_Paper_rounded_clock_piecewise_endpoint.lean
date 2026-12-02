-- Prove2me | Theorems.hex_b8.hex_01.Thm_UnitaryProducts_Paper_rounded_clock_piecewise_endpoint
-- name    : UnitaryProducts.Paper.rounded_clock_piecewise_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:48.817684+00:00
-- url     : https://prove2.me/theorems/b8018ca3-4b4f-50fd-91f4-a2c8d58e2171
-- title:
--   Paper: rounded clock piecewise endpoint
-- statement:
--   The first line of (2.5) (`eq:rounded`): the endpoint is the product with a half step at
--   both ends and full steps in between, by the piecewise-product formula (2.4)
--   (`eq:piecewise-product`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L155-L178
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L155-L178

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.rounded_clock_piecewise_endpoint (H : ℝ → 𝕄)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian) (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 1 ≤ N)
    (V : ℝ → 𝕄) (hV : IsEvolution (fun t ↦ H ((⌊(N : ℝ) * t / T + 1 / 2⌋ : ℝ) / N)) V 0 T) :
    V T = UnitaryProducts.pieceProduct (roundedClockDuration T N)
      (fun j : ℕ ↦ H (j/N)) (N+1) := by sorry
