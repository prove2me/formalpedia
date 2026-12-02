-- Prove2me | Theorems.hex_a3.hex_a3.Thm_UnitaryProducts_PaperProof_circular_band_gap_pos
-- name    : UnitaryProducts.PaperProof.circular_band_gap_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:27.371976+00:00
-- url     : https://prove2.me/theorems/a3a33391-e930-5991-9557-463c423f09fd
-- title:
--   Paper Proof: circular band gap pos
-- statement:
--   The circular gap of a nonempty proper band is positive: the phases in one
--   open turn form a finite set, and all its cross-band circular distances are positive.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L31-L59
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorWalkLeakage.lean#L31-L59

module
public import Definitions.hex_8f.hex_b6.Def_UnitaryProducts_PaperProof_LemWalkBands
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_9e.hex_ab.Def_UnitaryProducts_PaperProof_WalkBandProjector
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_f7.hex_de.Def_UnitaryProducts_PaperProof_CorWalkLeakage
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1
omit [NeZero d]

theorem UnitaryProducts.PaperProof.circular_band_gap_pos (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hband : circularBand W α β) {s : ℝ} (hs : s ∈ K) :
    0 < circularGap (W s) (α s) (β s) := by sorry
