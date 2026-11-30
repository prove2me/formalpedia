-- Prove2me | Theorems.hex_6b.hex_28.Thm_FullHolant_Supplement_lemma_F_5_2_bezout
-- name    : FullHolant.Supplement.lemma_F_5_2_bezout
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:02:28.266+00:00
-- url     : https://prove2.me/theorems/6b281fdc-0d2b-598a-a121-9a9a0cd1c85d
-- title:
--   Lemma F.5.2 (Bézout step) — iterated Bézout identity over a finite set of half-charges
-- statement:
--   Let $C \subseteq \mathbb Z$ be a finite set of half-charges, and let $d = \gcd(C)$, the normalized (nonnegative) greatest common divisor.
--
--   1. **Iterated Bézout identity.** There are integers $(u_c)_{c \in C}$ with
--   $$\sum_{c \in C} u_c\, c = d.$$
--   2. **Divisibility.** $d$ divides every $c \in C$.
--
--   In Lemma F.5.2, $C$ is the set of nonzero supported half-charges of the input signature set, and $d = \gcd(C)$ is the height of the mountain to be produced. Item 1 supplies the vector $u$ used to build the multiplicity lists $n^{\pm} = \pm u + kv$. Item 2 is the divisibility of every supported half-charge by $d$, which is preserved through all later gadgets.
--
--   **Formalization Note.** $C$ is a `Finset ℤ`, $\gcd(C)$ is `C.gcd id`, and $u$ is a function $\mathbb Z \to \mathbb Z$ whose values off $C$ are irrelevant.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.5.2 ('Bézout's identity, iterated over the finite set C, supplies an integer vector u ∈ Z^C with Σ_{c∈C} u_c c = d [Apo76, Section 1.3, Theorem 1.2]'), p.F-26 (PDF p.44); d is the gcd of the nonzero supported half-charges.

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open Finset

namespace FullHolant.Supplement

theorem lemma_F_5_2_bezout (S : Finset ℤ) :
    (∃ u : ℤ → ℤ, ∑ c ∈ S, u c * c = S.gcd id) ∧ (∀ c ∈ S, S.gcd id ∣ c) := by sorry

end FullHolant.Supplement
