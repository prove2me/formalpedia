-- Prove2me | Theorems.hex_ba.hex_b9.Thm_Kozyakin2026_theorem2
-- name    : Kozyakin2026.theorem2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:57:18.566264+00:00
-- url     : https://prove2.me/theorems/bab9ea36-d92e-5be7-acdc-25cafdde5abb
-- title:
--   Theorem 2: (8) and (9) are equivalent
-- statement:
--   For finite sets $\mathcal A,\mathcal B$ and any norm: the condition that every $\{A_n\}$ admits $\{B_n\}$ with $\sup_{n\ge m\ge1}\|A_nB_n\cdots A_mB_m\|<\infty$ holds if and only if there is one constant $C$ such that every $\{A_n\}\in\mathcal A^{\mathbb N}$ admits $\{B_n\}$ with $\|A_nB_n\cdots A_mB_m\|\le C$ for all $n\ge m\ge1$.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), Theorem 2 (with (9) read over $\mathcal A^{\mathbb N}$, as its proof concludes)

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem theorem2 {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (h𝒜 : 𝒜.Finite) (hℬ : ℬ.Finite) (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ) :
    Cond8 𝒜 ℬ nrm ↔ Cond9 𝒜 ℬ nrm := by sorry

end Kozyakin2026
