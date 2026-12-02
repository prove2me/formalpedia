-- Prove2me | Theorems.hex_a8.hex_26.Thm_UnitaryProducts_PaperProof_phase_conjugation
-- name    : UnitaryProducts.PaperProof.phase_conjugation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:45.559835+00:00
-- url     : https://prove2.me/theorems/a826bb7d-4891-5d6c-b316-ea2b5ec2c945
-- title:
--   Paper Proof: phase conjugation
-- statement:
--   A scalar phase cancels from conjugation, so centering leaves the frame
--   unchanged, as stated immediately after equation `eq:centre`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L269-L276
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/RotatingFrame.lean#L269-L276

module
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.phase_conjugation (θ : ℝ) (V X : 𝕄) :
    star (Complex.exp ((θ : ℂ) * I) • V) * X *
      (Complex.exp ((θ : ℂ) * I) • V) = star V * X * V := by sorry
