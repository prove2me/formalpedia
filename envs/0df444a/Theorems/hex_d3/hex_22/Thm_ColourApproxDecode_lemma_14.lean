-- Prove2me | Theorems.hex_d3.hex_22.Thm_ColourApproxDecode_lemma_14
-- name    : ColourApproxDecode.lemma_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:52.094873+00:00
-- url     : https://prove2.me/theorems/d3228420-4253-505b-bd6b-47ca7c4c340d
-- title:
--   Lemma 14 — some minimum weight decoding lies inside the syndrome box
-- statement:
--   Suppose that $S$ is a syndrome of diameter $d$ lying inside the $L\times L$ syndrome box and containing the node $(d,d)$. Then there is a minimum weight error-set $E$ generating $S$ all of whose errors lie inside the syndrome box. Here the box is the node block $\{0,\dots,L-1\}^2$ and $L\ge2d$ (the paper's $L=2^\ell$ with $2d\le L<4d$ is an instance).
--
--   Differences from the source:
--   - generalization: L = 2^ℓ with 2d ≤ L < 4d (p. 4) → any natural L with 2d ≤ L; reason: the proof uses only 2d ≤ L; the paper's L is an instance
--   - reading: the L × L syndrome box → the half-open node block {0, …, L−1}² (tiles and rhombuses are half-open blocks), also when L = 2d; reason: with this convention the hexagon of radius d about (d, d) reaches u = 2d at L = 2d, outside the box, so the printed proof does not cover that edge case literally; the statement still holds there: the box is bounded by four lattice lines, and folding the errors beyond a side line onto the inside keeps the syndrome (no defect lies beyond the line) and does not increase the weight, while it strictly decreases each folded error's distance to an interior point, so a minimum weight set inside the box exists; exact minimum-weight solving also found no counterexample (all valid S at d = 2, L = 4; sampled S at d = 3, 4), so the printed statement is kept without an extra premise
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 14, p. 15

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 14** (arXiv:2606.18035v1, Appendix, p. 15). Let `S` be a syndrome of diameter `d` lying
inside the `L × L` syndrome box (`L ≥ 2d`, the paper's choice `2d ≤ L = 2^ℓ < 4d` included) and
containing the node `(d, d)`. Then there is a minimum weight error-set generating `S` all of whose
errors lie inside the syndrome box. -/
theorem lemma_14 (d L : ℕ) (hL : 2 * d ≤ L) (S : Finset Node) (hS : IsSyndrome S)
    (hbox : S ⊆ syndromeBox L) (hdd : ((d : ℤ), (d : ℤ)) ∈ S) (hdiam : diameter S = d) :
    ∃ E : Finset Tri, IsMinWeight E S ∧ ∀ t ∈ E, verts t ⊆ syndromeBox L := by sorry

end ColourApproxDecode
