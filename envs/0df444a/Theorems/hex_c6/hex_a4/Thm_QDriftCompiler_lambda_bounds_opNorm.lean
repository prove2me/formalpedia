-- Prove2me | Theorems.hex_c6.hex_a4.Thm_QDriftCompiler_lambda_bounds_opNorm
-- name    : QDriftCompiler.lambda_bounds_opNorm
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:44.434705+00:00
-- url     : https://prove2.me/theorems/c6a45ebd-75bb-50b5-ba3a-6a3d0b6a5e27
-- title:
--   $\lambda$ upper bounds the largest singular value of $H$ (p. 2): $\|H\|\le\lambda$
-- statement:
--   Setting: $\mathbb C^d$ with $d\times d$ complex matrices as operators; $H=\sum_{j=1}^L h_jH_j$ with $L\ge1$, every $H_j$ Hermitian with $\|H_j\|\le1$ (operator norm), every $h_j>0$, $\lambda=\sum_jh_j$. Then $\|H\|\le\lambda$, i.e. $\lambda$ upper bounds the largest singular value of $H$.
--
--   Differences from the source:
--   - generalization: every H_j normalised, ‖H_j‖ = 1 (p. 2) → opNorm (Hs j) ≤ 1; reason: the argument uses only ‖H_j‖ ≤ 1; normalised terms satisfy it, so the statement specializes to the source
--   - encoding: terms j = 1, …, L → j : Fin L (0-based); reason: relabelling of the index set; same instances
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, λ upper bounds the largest singular value of H (p. 2) (p. 2)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, p. 2: `λ = Σ_j h_j` upper bounds the largest singular value of
`H = Σ_j h_j H_j`, i.e. `‖H‖ ≤ λ` (`H_j` Hermitian, `‖H_j‖ ≤ 1`, `h_j > 0`). -/
theorem lambda_bounds_opNorm {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) :
    opNorm (hamiltonian h Hs) ≤ lam h := by sorry

end QDriftCompiler
