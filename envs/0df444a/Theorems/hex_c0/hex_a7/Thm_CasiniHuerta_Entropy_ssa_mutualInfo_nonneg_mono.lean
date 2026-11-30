-- Prove2me | Theorems.hex_c0.hex_a7.Thm_CasiniHuerta_Entropy_ssa_mutualInfo_nonneg_mono
-- name    : CasiniHuerta.Entropy.ssa_mutualInfo_nonneg_mono
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:31:08.316796+00:00
-- url     : https://prove2.me/theorems/c0a7c291-f0b9-5809-8eab-7dae6abec499
-- title:
--   Eqs. (7)–(8) — strong subadditivity makes the mutual information positive and monotone
-- statement:
--   Let $S$ be a real-valued entropy function on the subsets of a set $X$ that is strongly subadditive,
--   $$S(A) + S(B)\ge S(A\cup B) + S(A\cap B)\quad\text{for all } A, B, \qquad (6)$$
--   and assigns entropy $0$ to the empty region. Let $I(A,B) = S(A) + S(B) - S(A\cup B)$ be the mutual information (1). Then:
--
--   1. $I(A,B)\ge 0$ for all non-intersecting regions $A, B$ (7);
--   2. $I(A,B)\le I(A,C)$ whenever $B\subseteq C$ and $C$ does not intersect $A$ (8).
--
--   Positivity and monotonicity are the two properties of the mutual information that the paper's Section 3 transfers to the extensive bi-current, where they become the light-cone positivity (17).
--
--   **Formalization Note** $S(\emptyset) = 0$ is the entropy of the empty region; only (7) uses it (a constant $S\equiv-1$ is strongly subadditive and has $I = -1$).
--
--   Differences from the source:
--   - generalization: S is the von Neumann entropy of the vacuum state reduced to a region → any real set function S with strong subadditivity (6) and S(∅) = 0; reason: the paper derives (7) and (8) from (6) alone; the von Neumann entropy is strongly subadditive [Lieb–Ruskai] and vanishes on the empty region, so it is an instance
--   - reading: I(A, B) is defined for non intersecting regions; (8) for B ⊆ C → (7) for disjoint A, B; (8) for B ⊆ C with A disjoint from C; reason: both mutual informations in (8) must be defined, which by (1) requires A to be disjoint from B and from C
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 3 (PDF 3), Eqs. (6)–(8)

import Mathlib
import Definitions.hex_3c.hex_c6.Def_CasiniHuerta_Entropy_mutualInfo

namespace CasiniHuerta.Entropy

/-- arXiv:0812.1773v2, Eqs. (6)–(8), p. 3 (PDF 3). If an entropy set function `S` is strongly
subadditive (6) and `S(∅) = 0`, then the mutual information `I(A, B) = S(A) + S(B) - S(A ∪ B)` is
nonnegative on non-intersecting regions (7) and monotonically increasing in its second argument
(8): `I(A, B) ≤ I(A, C)` whenever `B ⊆ C` and `C` does not meet `A`.

Formalization Note: `S(∅) = 0` (the entropy of the empty region) is the standing convention of
the setting; (8) does not need it. -/
theorem ssa_mutualInfo_nonneg_mono {X : Type*} (S : Set X → ℝ) (hssa : StrongSubadditive S)
    (hempty : S ∅ = 0) :
    (∀ A B : Set X, Disjoint A B → 0 ≤ mutualInfo S A B) ∧
    (∀ A B C : Set X, B ⊆ C → Disjoint A C → mutualInfo S A B ≤ mutualInfo S A C) := by sorry

end CasiniHuerta.Entropy
