-- Prove2me | Theorems.hex_9c.hex_6a.Thm_LefebvreVariations_ahlswede_khachatrian_four_n_two
-- name    : LefebvreVariations.ahlswede_khachatrian_four_n_two
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:30:01.371276+00:00
-- url     : https://prove2.me/theorems/9c6a14dd-a4ec-41db-9be5-89311562d39b
-- title:
--   Lefebvre's variations, No. 299 — on a theme by Ahlswede and Khachatrian: a 2-intersecting family of 4-subsets of an 8-set has at most 17 members
-- statement:
--   Let $\mathcal A$ be a family of $4$-element subsets of an $8$-element set such that any two members of $\mathcal A$ share at least $2$ elements. Then
--   $$
--   2\,|\mathcal A|\ \le\ \binom{8}{4}-\binom{4}{2}^{2}=70-36=34,\qquad\text{i.e. } |\mathcal A|\le 17 .
--   $$
--
--   This is the case $n=2$ of the "$4n$" bound for $2$-intersecting families of $2n$-subsets of a $4n$-set. The bound is attained: the family of all $4$-subsets of $\{1,\dots,8\}$ containing at least three elements of $\{1,2,3,4\}$ has $1+4\cdot 4=17$ members and is $2$-intersecting. It is the extremal case predicted by the Ahlswede–Khachatrian complete intersection theorem.
--
--   **Formalization Note** `A : Finset (Finset (Fin 8))`, every member has cardinality $4$, and any two members (including a member with itself, which is harmless) satisfy `2 ≤ (s ∩ t).card`. The right-hand side is natural-number arithmetic `Nat.choose 8 4 - (Nat.choose 4 2)^2 = 34`, with no truncation issue. The parent's own `Family`, `Sized` and `Inter` definitions are not imported; they are restated by hand for `n = 2`.
--
--   **Why this is a variation.** Variation on AhlswedeKhachatrian.four_n (Open): the 4n bound 2|A| <= C(4n,2n) - C(2n,n)^2 for 2-intersecting families of 2n-subsets of a 4n-set, played at n = 2 (8 points, 4-subsets, bound 34). Self-contained restatement for n = 2; the parent's definitions are not imported, so it is not a formal special case, and the parent stays open for n >= 3.
--    Note: the 4n bound is a theorem in the literature (Ahlswede–Khachatrian, 1997) although it is open on the platform; the n = 2 value 17 was confirmed by an exhaustive maximum-clique computation. The citation of the 1997 paper was confirmed by web search for the 4m-conjecture statement; page numbers are cited from memory.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   R. Ahlswede and L. H. Khachatrian, The complete intersection theorem for systems of finite sets, European J. Combin. 18 (1997), 125-136 (cited from memory) gives the maximum 17 for k=4, t=2, n=8 (family of sets with >= 3 elements in {1,2,3,4}). The value 17 was also confirmed by an exhaustive maximum-clique computation on the 70 four-subsets of an 8-set.

import Mathlib

namespace LefebvreVariations

/-- The 4n conjecture bound for n = 2: a family of 4-subsets of an 8-set, any two of which share at least 2 elements, has at most 17 members (equivalently 2|A| <= C(8,4) - C(4,2)^2 = 34).
-/
theorem ahlswede_khachatrian_four_n_two (A : Finset (Finset (Fin 8)))
    (hsized : ∀ s ∈ A, s.card = 4)
    (hinter : ∀ s ∈ A, ∀ t ∈ A, 2 ≤ (s ∩ t).card) :
    2 * A.card ≤ Nat.choose 8 4 - (Nat.choose 4 2) ^ 2 := by
  sorry

end LefebvreVariations
