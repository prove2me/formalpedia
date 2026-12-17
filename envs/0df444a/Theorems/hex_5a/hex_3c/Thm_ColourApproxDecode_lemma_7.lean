-- Prove2me | Theorems.hex_5a.hex_3c.Thm_ColourApproxDecode_lemma_7
-- name    : ColourApproxDecode.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:51.714824+00:00
-- url     : https://prove2.me/theorems/5a3c4386-362f-594f-89ff-ed255f7ee8a0
-- title:
--   Lemma 7 — at most $36(M+1)$ interior portal errors among the four children
-- statement:
--   Let $R$ be a rhombus at level $i$ of the rhombus-tree that has children ($-1\le i\le\ell-3$; $R_0$ included), with children $R_1,\dots,R_4$, for any offset and $M$ a power of two. Let $P$ be the set of errors that are portal errors for one of the children (level-$(i+1)$ portal errors having a node in $R$) but are not boundary errors for $R$ (of level $i$). Then $|P|\le36(M+1)$.
--
--   Differences from the source:
--   - encoding: R at level i with children R₁, …, R₄ → R at depth n = i + 1 with n + 2 ≤ ℓ (R₀ at n = 0); portal errors for a child = level-n portal errors having a node in R; reason: the children partition R, and a level −1 boundary error does not exist
--   - reading: level-i portal error = boundary error with all of its checks in level-i portal tiles (p. 5) → only the nodes of the error inside R₀ must lie in portal tiles; nodes outside R₀ are in no rhombus and unconstrained; reason: boundary convention at R₀'s outer boundary, from the paper: p. 5 says that when a rhombus has fewer than M tiles per side 'all boundary errors are portal errors', and the proof of Lemma 10 (p. 9) says a rhombus with a forbidden error has M + 1 portal tiles per side; under the literal reading an error crossing R₀'s outer boundary would be forbidden for every M (e.g. L = 4, M = 64, offset (−1,−1), the down face at (−2,2)), and Lemma 10's bound 11L/(3·2^i·M) < 1 would then fail
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 7, p. 7

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

open Classical in
/-- **Lemma 7** (arXiv:2606.18035v1, p. 7). Let `R` be a rhombus of the rhombus-tree with children
(depth `n`, level `n - 1`, `n + 2 ≤ ℓ`, so `R₀` is included at `n = 0`), position `(a, b)`, for
any offset. Let `P` be the set of errors that are portal errors for one of its four children
(level-`n` portal errors having a node in `R`) but are not boundary errors for `R` (of level
`n - 1`). Then `|P| ≤ 36(M + 1)`. -/
theorem lemma_7 (ℓ : ℕ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (n : ℕ) (hn : n + 2 ≤ ℓ)
    (a b : ℤ) (ha : 0 ≤ a ∧ a < 2 ^ n) (hb : 0 ≤ b ∧ b < 2 ^ n) :
    ((trisMeeting (rhombusNodes ℓ o n a b)).filter
      (fun t => IsPortalErr ℓ o M n t ∧ ¬ IsBoundaryAtDepth ℓ o n t)).card ≤ 36 * (M + 1) := by sorry

end ColourApproxDecode
