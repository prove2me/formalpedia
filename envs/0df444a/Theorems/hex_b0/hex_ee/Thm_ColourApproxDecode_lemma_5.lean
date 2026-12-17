-- Prove2me | Theorems.hex_b0.hex_ee.Thm_ColourApproxDecode_lemma_5
-- name    : ColourApproxDecode.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:24.44956+00:00
-- url     : https://prove2.me/theorems/b0ee1f27-8116-5d69-81f3-7f119f0a37f6
-- title:
--   Lemma 5 — a portal tile of a rhombus is a portal tile of every sub-rhombus containing it
-- statement:
--   Suppose that $R$ is a rhombus of the rhombus-tree and $P$ a portal tile of $R$, and that $R'$ is a sub-rhombus (a descendant of $R$ in the tree) containing $P$. Then $P$ is also a portal tile of $R'$. Here $M$ is a power of two, tiles are indexed relative to $R_0$ ($0\le A,B<2L/4$), and the rhombus containing a tile at depth $n$ is determined by the tile, so the statement reads: portal at depth $n$ implies portal at every depth $n'\in[n,\ell-1]$.
--
--   Differences from the source:
--   - reading: R′ is a sub-rhombus containing P → R′ is the rhombus of the tree at a depth n′ ≥ n containing P (a descendant of R); reason: the proof uses the alignment of the rhombus-tree ('by the definition of the rhombus-tree … v is a multiple of 2^j')
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 5, p. 6

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 5** (arXiv:2606.18035v1, p. 6). Let `R` be a rhombus of the rhombus-tree (depth `n`)
and `P` a tile of `R₀` (index `(A, B)`, `0 ≤ A, B < 2^(ℓ-1) = 2L/4`) that is a portal tile of `R`.
Then `P` is a portal tile of every sub-rhombus `R'` of the tree containing it (the depth-`n'`
rhombus containing `P`, `n ≤ n' ≤ ℓ - 1`). -/
theorem lemma_5 (ℓ M : ℕ) (hM : IsPow2 M) (n n' : ℕ) (hnn' : n ≤ n') (hn' : n' + 1 ≤ ℓ)
    (A B : ℤ) (hA : 0 ≤ A ∧ A < 2 ^ (ℓ - 1)) (hB : 0 ≤ B ∧ B < 2 ^ (ℓ - 1))
    (hP : IsPortalTile ℓ M n A B) : IsPortalTile ℓ M n' A B := by sorry

end ColourApproxDecode
