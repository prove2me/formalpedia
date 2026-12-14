-- Prove2me | Theorems.hex_a8.hex_f1.Thm_RenyiGapFreeGirth_lemma_5_3
-- name    : RenyiGapFreeGirth.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:48.32612+00:00
-- url     : https://prove2.me/theorems/a8f1d0a8-d835-53d5-9de6-9861d9ac24d6
-- title:
--   Lemma 5.3 (A length-three free encoding): $c_{ij}=a_ib_ja_i^{-1}$ freely generate $F_{2048}$ and lengths at most triple
-- statement:
--   Let $A=F_{64}=\langle a_1,\dots,a_{64}\rangle$, $B=F_{32}=\langle b_1,\dots,b_{32}\rangle$, $A*B\cong F_{96}$, and $c_{ij}=a_ib_ja_i^{-1}$ (97). Then the 2048 elements $c_{ij}$ freely generate a subgroup of $A*B$ isomorphic to $F_{2048}$, and every reduced word of length $L$ in the letters $c_{ij}^{\pm1}$ expands to a word of reduced length at most $3L$ in the free basis $\{a_1,\dots,a_{64},b_1,\dots,b_{32}\}$.
--
--   Differences from the source:
--   - encoding: "the c_ij freely generate a subgroup isomorphic to F_2048" → the homomorphism FreeGroup (Fin 64 × Fin 32) → FreeGroup (Fin 64 ⊕ Fin 32), (i,j) ↦ a_i b_j a_i^{-1}, is injective; reason: free generation is injectivity of the induced map from the free group on the symbols
--   - encoding: a reduced word of length L in the c_ij^{±1} and the reduced length of its expansion → FreeGroup.norm w and FreeGroup.norm (cEnc w); reason: norm is the reduced word length
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Lemma 5.3, p. 24

import Mathlib
import Definitions.hex_fb.hex_02.Def_RenyiGapFreeGirth_FreeModel

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-- **Lemma 5.3 (A length-three free encoding)**, arXiv:2610.06533v1, p. 24.
In `A ∗ B = ⟨a₁, …, a₆₄, b₁, …, b₃₂⟩ ≅ F₉₆`, the 2048 elements `c_ij = a_i b_j a_i^{−1}` (97) freely
generate a subgroup isomorphic to `F₂₀₄₈` (the homomorphism from the free group on the symbols
`c_ij` is injective), and every reduced word of length `L` in the `c_ij^{±1}` expands to a word of
reduced length at most `3L` in the free basis `{a_i, b_j}`. -/
theorem lemma_5_3 :
    Function.Injective cEnc ∧ ∀ w : FreeGroup (Fin 64 × Fin 32), (cEnc w).norm ≤ 3 * w.norm := by sorry

end RenyiGapFreeGirth
