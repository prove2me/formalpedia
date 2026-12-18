-- Prove2me | Theorems.hex_5b.hex_62.Thm_ColourApproxDecode_lemma_10
-- name    : ColourApproxDecode.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:24.802782+00:00
-- url     : https://prove2.me/theorems/5b62177e-d43b-5cb2-a3f7-e4297333ad23
-- title:
--   Lemma 10 — a forbidden error is replaced by a portal respecting set of the same syndrome and weight at most $11L/(3\cdot2^iM)$
-- statement:
--   Let $f$ be a forbidden error (at some level $0,\dots,\ell-2$), for any offset and $M$ a power of two, and let $i$ be the minimum level at which $f$ is a boundary error (the largest rhombus). Then there is a portal respecting error-set $E_f$ with the same syndrome as $f$ and
--   $$|E_f|\le\frac{11L}{3\times2^iM}.$$
--   Moreover (from the proof), if $f$ lies inside $R_0$ then every node of every error of $E_f$ lies in $R_0$, in one of the level-$i$ rhombuses meeting $f$.
--
--   Differences from the source:
--   - generalization: the conclusion of Lemma 10 → the conclusion plus a companion clause: if f is inside R₀, every error of E_f has its nodes in R₀ within the level-i rhombuses meeting f; reason: the proof builds E_f in the tiles on both sides of the separating side (p. 9); Lemma 4's companion clause uses it
--   - encoding: weight at most 11L/(3×2^i M) = O(L/(2^i M)) → |E_f| ≤ 11·2^ℓ/(3·2^i·M) in ℝ; reason: the O-term restates the explicit bound
--   - reading: level-i portal error = boundary error with all of its checks in level-i portal tiles (p. 5) → only the nodes of the error inside R₀ must lie in portal tiles; nodes outside R₀ are in no rhombus and unconstrained; reason: boundary convention at R₀'s outer boundary, from the paper: p. 5 says that when a rhombus has fewer than M tiles per side 'all boundary errors are portal errors', and the proof of Lemma 10 (p. 9) says a rhombus with a forbidden error has M + 1 portal tiles per side; under the literal reading an error crossing R₀'s outer boundary would be forbidden for every M (e.g. L = 4, M = 64, offset (−1,−1), the down face at (−2,2)), and Lemma 10's bound 11L/(3·2^i·M) < 1 would then fail
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 10, p. 8

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 10** (arXiv:2606.18035v1, p. 8; proof p. 9). Let `L = 2^ℓ`, `M` a power of two and any
offset. Let `f` be a forbidden error (at some level `0, …, ℓ - 2`) and `i` the minimum level at
which it is a boundary error. Then there is a portal respecting error-set `E_f` with the same
syndrome as `f` and weight at most `11L / (3 · 2^i · M)`; and if `f` lies inside `R₀`, every node
of every error of `E_f` lies in `R₀`, in one of the level-`i` rhombuses meeting `f`. -/
theorem lemma_10 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) (M : ℕ) (hM : IsPow2 M) (f : Tri)
    (hforb : ∃ j : ℕ, j + 2 ≤ ℓ ∧ IsForbidden ℓ o M j f) (i : ℕ)
    (hi : IsBoundaryErr ℓ o i f) (hmin : ∀ j < i, ¬ IsBoundaryErr ℓ o j f) :
    ∃ Ef : Finset Tri, IsPortalRespecting ℓ o M Ef ∧ syndrome Ef = syndrome {f} ∧
      (Ef.card : ℝ) ≤ 11 * (2 : ℝ) ^ ℓ / (3 * 2 ^ i * M) ∧
      ((∀ p ∈ verts f, InR0 ℓ o p) →
        ∀ t ∈ Ef, ∀ p ∈ verts t, InR0 ℓ o p ∧
          ∃ q ∈ verts f, InR0 ℓ o q ∧ rhombusIdx ℓ o (i + 1) p = rhombusIdx ℓ o (i + 1) q) := by sorry

end ColourApproxDecode
