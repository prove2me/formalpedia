-- Prove2me | Theorems.hex_7d.hex_bb.Thm_ColourApproxDecode_lemma_8
-- name    : ColourApproxDecode.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:12.586065+00:00
-- url     : https://prove2.me/theorems/7dbbf387-3922-5ef8-9b92-1517cee80b61
-- title:
--   Lemma 8 — an error inside the tiles along one side of a rhombus is never forbidden
-- statement:
--   Suppose that $R$ is a rhombus of the rhombus-tree (any depth, any offset, $M$ a power of two) and that $f$ is a single error wholly contained in tiles of $R$ that are all adjacent to a given side $s$ of $R$. Then $f$ is not a forbidden error at any level $0,\dots,\ell-2$.
--
--   Differences from the source:
--   - encoding: tiles inside R adjacent to the side s → InSideTile: every node of f is in R₀, in R, and in the row or column of tiles of R along s (bottom, top, left or right diagonal); reason: the four sides of a rhombus in the paper's axes
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 8, p. 7

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 8** (arXiv:2606.18035v1, p. 7). Let `R` be a rhombus of the rhombus-tree (depth `n`,
position `(a, b)`, any offset) and `s` a side of `R`. If the error `f` is wholly contained in tiles
of `R` adjacent to `s`, then `f` is not a forbidden error at any level `0, …, ℓ - 2`. -/
theorem lemma_8 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (n : ℕ)
    (hn : n + 1 ≤ ℓ) (a b : ℤ) (ha : 0 ≤ a ∧ a < 2 ^ n) (hb : 0 ≤ b ∧ b < 2 ^ n) (s : Fin 4)
    (f : Tri) (hf : ∀ p ∈ verts f, InSideTile ℓ o n a b s p) :
    ∀ i : ℕ, i + 2 ≤ ℓ → ¬ IsForbidden ℓ o M i f := by sorry

end ColourApproxDecode
