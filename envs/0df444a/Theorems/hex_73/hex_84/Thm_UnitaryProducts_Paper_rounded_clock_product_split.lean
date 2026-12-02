-- Prove2me | Theorems.hex_73.hex_84.Thm_UnitaryProducts_Paper_rounded_clock_product_split
-- name    : UnitaryProducts.Paper.rounded_clock_product_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:51.925027+00:00
-- url     : https://prove2.me/theorems/73845b8d-2db1-5d03-b146-7498b8ab2cbd
-- title:
--   Paper: rounded clock product split
-- statement:
--   The second line of (2.5) (`eq:rounded`): splitting the initial half step leaves $N$ full
--   steps and a backward half step, in addition to the final forward half step.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L189-L209
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L189-L209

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

theorem UnitaryProducts.Paper.rounded_clock_product_split (H : ℝ → 𝕄) (T : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    UnitaryProducts.pieceProduct (roundedClockDuration T N) (fun j : ℕ ↦ H (j/N)) (N+1) =
      UnitaryProducts.evol (H 1) (T/(2*N)) *
        UnitaryProducts.pieceProduct (fun _ ↦ T/N) (fun j : ℕ ↦ H (j/N)) N *
        UnitaryProducts.evol (H 0) (-(T/(2*N))) := by sorry
