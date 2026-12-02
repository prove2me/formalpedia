-- Prove2me | Theorems.hex_6c.hex_fb.Thm_UnitaryProducts_Prose_midpoint_error_of_hermitian_samples
-- name    : UnitaryProducts.Prose.midpoint_error_of_hermitian_samples
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:11.17734+00:00
-- url     : https://prove2.me/theorems/6cfba5c1-7f64-5b42-9c89-13f8b86ddce6
-- title:
--   Prose: midpoint error of hermitian samples
-- statement:
--   Section 1: the midpoint comparison requires only Hermiticity of the
--   replacement samples, with their maximum sample error added to the oscillation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L46-L76
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L46-L76

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_1b.hex_ba.Def_UnitaryProducts_Prose_ExactCorrection
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Definitions.hex_01.hex_cb.Def_UnitaryProducts_Prose_Fidelity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.midpoint_error_of_hermitian_samples {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T) (hU : IsEvolution H U 0 T)
    (n : ℕ) (t : ℕ → ℝ) (ht : (variationCheckpoints H T n).2.1 t)
    (G : ℕ → 𝕄) (hG : ∀ j < n, (G j).IsHermitian) :
    ‖pieceProduct (scheduleDuration t n) G n - U T‖ ≤
      (∑ j ∈ Finset.range n, ∫ x in t j..t (j + 1),
        ‖H x - H ((t j + t (j + 1)) / 2)‖) +
      T * ⨆ j : Fin n, ‖H ((t j + t (j + 1)) / 2) - G j‖ := by sorry
