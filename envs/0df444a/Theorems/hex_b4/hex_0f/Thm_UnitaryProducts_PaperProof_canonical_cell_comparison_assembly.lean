-- Prove2me | Theorems.hex_b4.hex_0f.Thm_UnitaryProducts_PaperProof_canonical_cell_comparison_assembly
-- name    : UnitaryProducts.PaperProof.canonical_cell_comparison_assembly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:35:04.589195+00:00
-- url     : https://prove2.me/theorems/b40f2bbf-fe87-5200-95e6-3e7dad3511aa
-- title:
--   Paper Proof: canonical cell comparison assembly
-- statement:
--   Assemble the canonical pieces by Theorem 2.2 for the two supplied evolutions.
--   The cell boundary terms and the residual integral are kept separate.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CanonicalCell.lean#L26-L113
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CanonicalCell.lean#L26-L113

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_be.hex_45.Def_UnitaryProducts_PaperProof_ExponentialDefinitions
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.canonical_cell_comparison_assembly {T : ℝ} (hT : 0 < T) {N : ℕ}
    (hN1 : 0 < N) (H Hd U Vt : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T)
    (hVt : IsEvolution (fun t ↦ H (sample N (t / T))) Vt 0 T) (B E : ℝ)
    (hboundary : let Yr := allSampleCorrectorFamily T N H Hd hH
      ‖Yr 0 0‖ + ‖Yr N 0‖ +
        (∑ j ∈ Finset.Icc 1 N, ‖Yr j (-(1 / 2)) - Yr (j - 1) (1 / 2)‖) ≤ B)
    (hR : IntervalIntegrable
      (uniformPieceResidual T N H (uniformCorrectionPiece T N H Hd hH)) volume 0 1)
    (hres : (∫ s in (0 : ℝ)..1,
      ‖uniformPieceResidual T N H (uniformCorrectionPiece T N H Hd hH) s‖) ≤ E) :
    ‖Vt T - U T‖ ≤ B + E := by sorry
