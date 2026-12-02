-- Prove2me | Theorems.hex_60.hex_0e.Thm_UnitaryProducts_Paper_piecewise_product_error_le_integral
-- name    : UnitaryProducts.Paper.piecewise_product_error_le_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:34.059223+00:00
-- url     : https://prove2.me/theorems/600e24a6-a003-57a8-bfa7-c45f38723030
-- title:
--   Paper: piecewise product error le integral
-- statement:
--   The Duhamel bound for a product of exponentials, summed over the intervals (the proof of
--   Theorem 3.6): for checkpoints $t_0,\dots,t_n$ and Hermitian $G_j$,
--   $\|\prod_je^{-i(t_{j+1}-t_j)G_j}-U(T)\|\le\sum_j\int_{t_j}^{t_{j+1}}\|H(x)-G_j\|\,dx$.
--
--   The paper applies the Duhamel bound once, to the evolution of the piecewise-constant family $G$.
--   The proof instead
--   compares $U$ on each interval with the frozen evolution $V(x)=e^{-i(x-t_j)G_j}U(t_j)$ and
--   telescopes, using that each factor $e^{-i\tau G_j}$ is a contraction; the two bookkeepings agree.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L382-L453
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L382-L453

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.piecewise_product_error_le_integral {H U : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hreg : IsRegulated H 0 T)
    (hU : IsEvolution H U 0 T) (n : ℕ) (t : ℕ → ℝ)
    (ht : (variationCheckpoints H T n).2.1 t)
    (G : ℕ → 𝕄) (hG : ∀ j < n, (G j).IsHermitian) :
    ‖UnitaryProducts.pieceProduct (UnitaryProducts.scheduleDuration t n) G n-U T‖ ≤
      ∑ j ∈ Finset.range n, ∫ x in t j..t (j+1), ‖H x-G j‖ := by sorry
