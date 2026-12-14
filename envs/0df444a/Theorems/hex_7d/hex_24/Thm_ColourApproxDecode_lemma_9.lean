-- Prove2me | Theorems.hex_7d.hex_24.Thm_ColourApproxDecode_lemma_9
-- name    : ColourApproxDecode.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:53.09551+00:00
-- url     : https://prove2.me/theorems/7d24262f-57df-5c51-b338-eb091a026518
-- title:
--   Lemma 9 — the rhombus-tree has fewer than $L^2$ rhombuses
-- statement:
--   For $L=2^\ell$ ($\ell\ge1$) and any offset, the total number of rhombuses in the rhombus-tree, from $R_0$ (side $2L$) down to the $4\times4$ tiles, is less than $L^2$.
--
--   Differences from the source: none.
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Lemma 9, p. 7

import Mathlib
import Definitions.hex_7d.hex_18.Def_ColourApproxDecode_RhombusTree

set_option autoImplicit false

namespace ColourApproxDecode

/-- **Lemma 9** (arXiv:2606.18035v1, p. 7). For `L = 2^ℓ` and any offset, the total number of
rhombuses in the rhombus-tree (from `R₀` down to the tiles) is less than `L²`. -/
theorem lemma_9 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (o : ℤ × ℤ) :
    (rhombusTree ℓ o).card < (2 ^ ℓ) ^ 2 := by sorry

end ColourApproxDecode
