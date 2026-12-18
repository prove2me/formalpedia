-- Prove2me | Theorems.hex_9a.hex_2d.Thm_ColourApproxDecode_lemma_12
-- name    : ColourApproxDecode.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:57:29.343553+00:00
-- url     : https://prove2.me/theorems/9a2d33ee-def2-5d2b-9406-0f894e44af9a
-- title:
--   Lemma 12 — an error-set in a half plane with syndrome in the first three rows is projected into those rows
-- statement:
--   Suppose that $E$ is a set of errors in a half plane bounded by a line of monochromatic rows (oriented as in Figure 5a or any lattice-symmetric image of it), whose syndrome lies entirely in the first three rows of nodes (one row of each colour). Then there is an error-set $E'$ entirely contained in these three rows with $|E'|\le|E|$ whose syndrome equals that of $E$ except possibly on the third row.
--
--   Differences from the source:
--   - generalization: a half plane oriented as in Figure 5a → any of the six half planes {c ≤ φ(p)} with φ ∈ ±{u+2v, u−v, 2u+v} (rows φ = c, c+1, c+2); reason: the lattice symmetries map Figure 5a's orientation onto each of them; Lemma 13 uses the three sides of T, and Figure 5a's orientation is one instance
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 12, p. 11

import Mathlib
import Definitions.hex_3d.hex_b8.Def_ColourApproxDecode_Lattice

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 12** (arXiv:2606.18035v1, p. 11). Let `{p : c ≤ rowForm r p}` be a half plane bounded by
a line of monochromatic rows (any of the six orientations; rows `c`, `c + 1`, `c + 2` are its first
three rows, one of each colour). If every error of `E` lies in the half plane and the syndrome of
`E` lies in the first three rows, then there is an error-set `E'` contained in these three rows with
`|E'| ≤ |E|` whose syndrome equals that of `E` except possibly on the third row. -/
theorem lemma_12 (r : Fin 6) (c : ℤ) (E : Finset Tri)
    (hE : ∀ t ∈ E, ∀ p ∈ verts t, c ≤ rowForm r p)
    (hS : ∀ p ∈ syndrome E, rowForm r p ≤ c + 2) :
    ∃ E' : Finset Tri,
      (∀ t ∈ E', ∀ p ∈ verts t, c ≤ rowForm r p ∧ rowForm r p ≤ c + 2) ∧
      E'.card ≤ E.card ∧
      ∀ p : Node, rowForm r p ≠ c + 2 → (p ∈ syndrome E' ↔ p ∈ syndrome E) := by sorry

end ColourApproxDecode
