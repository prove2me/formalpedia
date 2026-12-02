-- Prove2me | Theorems.hex_6b.hex_1b.Thm_UnitaryProducts_PaperProof_band_phase_gap_lower
-- name    : UnitaryProducts.PaperProof.band_phase_gap_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:18.476154+00:00
-- url     : https://prove2.me/theorems/6b1b949e-5838-5b9e-a8db-18e056ccaab6
-- title:
--   Paper Proof: band phase gap lower
-- statement:
--   Section 1: a real band gap survives exponentiation with lower bound
--   `min (2π - w) γ`. This pointwise form applies to each band/complement pair;
--   `spectrum_evol_image` identifies those pairs with the exponential eigenvalues.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L163-L180
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L163-L180

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.band_phase_gap_lower {x y w γ : ℝ}
    (hwidth : |x - y| ≤ w) (hgap : γ ≤ |x - y|) :
    min (2 * π - w) γ ≤ angularDistance x y := by sorry
