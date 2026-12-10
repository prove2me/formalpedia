-- Prove2me | Theorems.hex_91.hex_41.Thm_Kozyakin2026_remark1_correction
-- name    : Kozyakin2026.remark1_correction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:57:44.244431+00:00
-- url     : https://prove2.me/theorems/914112d6-b597-5c07-bb6d-937a8a637d34
-- title:
--   Remark 1, algebraic step: a correction matrix $Q$ with $\tilde B\,(A_kB_k\cdots A_1B_1)\,Q=\tilde B$
-- statement:
--   If $\det(AB)\ne0$ for all $A\in\mathcal A$, $B\in\mathcal B$, or $\det(BA)\ne0$ for all such pairs, then for every sequence of factors from $\mathcal A$ and $\mathcal B$, every $k$ and every $\tilde B\in\mathcal B$ there is an $N\times N$ matrix $Q$ with $\tilde B\,(A_kB_k\cdots A_1B_1)\,Q=\tilde B$.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), Remark 1 (the paper's invertibility argument covers $N\le M$; the case $N>M$ is completed here)

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem remark1_correction {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (hcase : (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A * B).det ≠ 0) ∨ (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (B * A).det ≠ 0))
    (A : ℕ → Matrix (Fin N) (Fin M) 𝕜) (B : ℕ → Matrix (Fin M) (Fin N) 𝕜)
    (hA : ∀ i, A i ∈ 𝒜) (hB : ∀ i, B i ∈ ℬ) (k : ℕ) (Bt : Matrix (Fin M) (Fin N) 𝕜)
    (hBt : Bt ∈ ℬ) : ∃ Q : Matrix (Fin N) (Fin N) 𝕜, Bt * segProd A B 0 k * Q = Bt := by sorry

end Kozyakin2026
