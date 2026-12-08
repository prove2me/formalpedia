-- Prove2me | Theorems.hex_a9.hex_02.Thm_AHU_Hierarchy_theorem_11_3
-- name    : AHU.Hierarchy.theorem_11_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:24:10.705313+00:00
-- url     : https://prove2.me/theorems/a9024a92-a7ad-5c26-a4c2-594df78aced6
-- title:
--   Theorem 11.3: no elementary space or time bound for emptiness of extended regular expressions
-- statement:
--   Let $S(n)$ be any elementary function. Then there is no $S(n)$-space-bounded [hence no $S(n)$-time-bounded] DTM to decide whether an extended regular expression denotes the empty set.
--
--   Differences from the source:
--   - reading: 'an encoding similar to that in Lemma 10.3' (footnote, p. 417): +, *, ∅, ε and parentheses denote themselves, the ith alphabet symbol is #w# with w decimal (p. 398) → AHU.Hierarchy.ERegex.encode: symbols are natural numbers written #decimal#, every composite expression fully parenthesized ((R+S), (RS), (R*), (R∩S), (¬R)), the alphabet of an expression is the set of symbols occurring in it; reason: the book leaves parenthesization and the alphabet of an encoded expression implicit; full parenthesization makes the code injective, and the expressions built in the proofs mention every symbol of their alphabet
--   - generalization: a DTM to decide whether an extended regular expression denotes the empty set → a multitape DTM over Γ that, on the code of every extended expression R, accepts iff R denotes the empty set (complements over the symbols of R); nothing required on other inputs, no halting required; reason: every deciding DTM satisfies the hypothesis, so excluding all such machines specializes to the book's statement
--   - encoding: S(n)-space-bounded (time-bounded): space (time) complexity at most S(n) (pp. 30–31) → ∀ n, M.spaceComplexity n ≤ S n (resp. M.timeComplexity n ≤ S n) in ℕ∞, with S : ℕ → ℕ; reason: Lean convention; a space or time bound is an integer, so a real-valued S can be replaced by ⌊S⌋, which is elementary when S is
--   - reading: '[hence no S(n)-time-bounded]' → a second conclusion excluding S(n)-time-bounded deciders; reason: the bracketed clause is a claim of the theorem
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 11.3, p. 422

import Mathlib
import Definitions.hex_ac.hex_7e.Def_AHU_Hierarchy_NDTM
import Definitions.hex_fd.hex_33.Def_AHU_Hierarchy_ERegex_encode
import Definitions.hex_46.hex_98.Def_AHU_Hierarchy_IsElementary

/-!
Theorem 11.3 — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer Algorithms* (1974),
p. 422.

"Let `S(n)` be any elementary function.  Then there is no `S(n)`-space-bounded [hence no
`S(n)`-time-bounded] DTM to decide whether an extended regular expression denotes the empty set."

A DTM decides emptiness if, on the encoding of every extended expression `R` (over `Γ`, `Sym`), it
accepts exactly when `R` denotes the empty set, complements being taken over the alphabet of `R`
(no condition on other inputs).  `S(n)`-space-bounded (`-time-bounded`): the worst-case space
(time) over inputs of length `n` is at most `S(n)` for every `n` (§1.6, pp. 30–31).  Both the
space and the bracketed time clause are stated.
-/

namespace AHU.Hierarchy

/-- **Theorem 11.3** (p. 422). -/
theorem theorem_11_3 (S : ℕ → ℕ) (hS : IsElementary S) :
    (¬ ∃ M : NDTM Sym, M.IsDeterministic ∧
        (∀ R : ERegex ℕ, M.Accepts R.encode ↔ R.DenotesEmpty) ∧
        ∀ n, M.spaceComplexity n ≤ (S n : ℕ∞)) ∧
    (¬ ∃ M : NDTM Sym, M.IsDeterministic ∧
        (∀ R : ERegex ℕ, M.Accepts R.encode ↔ R.DenotesEmpty) ∧
        ∀ n, M.timeComplexity n ≤ (S n : ℕ∞)) := by sorry

end AHU.Hierarchy
