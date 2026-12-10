-- Prove2me | Theorems.hex_d1.hex_9f.Thm_Kozyakin2026_segProd_add
-- name    : Kozyakin2026.segProd_add
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:25:35.951668+00:00
-- url     : https://prove2.me/theorems/d19f6acc-fcdb-5d08-a9cc-fc67fb621d13
-- title:
--   Splitting an alternating product into its last $j$ and first $l$ pairs
-- statement:
--   The product of the $l+j$ alternating pairs starting at index $m$ equals the product of the $j$ pairs starting at $m+l$ times the product of the $l$ pairs starting at $m$.
-- source:
--   V. Kozyakin, The problem of boundedness of matrix products with alternating factors from two sets of matrices revisited, arXiv:2611.40825v1 (2026), used in Remark 1 and in the proof of Theorem 2

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib

namespace Kozyakin2026

theorem segProd_add {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (A : ℕ → Matrix (Fin N) (Fin M) 𝕜)
    (B : ℕ → Matrix (Fin M) (Fin N) 𝕜) (m l j : ℕ) :
    segProd A B m (l + j) = segProd A B (m + l) j * segProd A B m l := by sorry

end Kozyakin2026
