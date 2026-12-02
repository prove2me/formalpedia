-- Prove2me | Theorems.hex_c2.hex_c6.Thm_UnitaryProducts_Prose_adjacent_corrector_jump_le_inclusive
-- name    : UnitaryProducts.Prose.adjacent_corrector_jump_le_inclusive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:33:33.807173+00:00
-- url     : https://prove2.me/theorems/c2c6fbbd-39c3-532f-8060-fc092b3f358c
-- title:
--   Prose: adjacent corrector jump le inclusive
-- statement:
--   Section 1: the `O(T⁻²)` neighboring endpoint-value bound holds for
--   all neighboring samples, including the pairs `(0,1)` and `(T-1,T)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L113-L154
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Fidelity.lean#L113-L154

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

theorem UnitaryProducts.Prose.adjacent_corrector_jump_le_inclusive [NeZero d] {H Hd : ℝ → 𝕄} {N : ℕ}
    (hN : 2 ≤ N) {w h : ℝ} (hw : w < 2 * π) (hH : ∀ s ∈ Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖Hd s‖ ≤ h) (hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖Hd t - Hd s‖ ≤ h * |t - s|) (hdiff : ∀ j : ℕ, ∀ hj : j ≤ N, ∀ p q,
      |(hH _ (unit_sample_mem_le hj)).eigenvalues p -
        (hH _ (unit_sample_mem_le hj)).eigenvalues q| ≤ w) (j : ℕ) (hjN : j < N) :
    ‖frameOp (H ((j + 1 : ℕ) / N)) ((1 / N : ℝ) • Hd ((j + 1 : ℕ) / N)) -
      frameOp (H ((j : ℝ) / N)) ((1 / N : ℝ) • Hd ((j : ℝ) / N))‖ ≤
      (frameBound w * h + 2 * frameLip w * h ^ 2) / (N : ℝ) ^ 2 := by sorry
