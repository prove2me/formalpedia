-- Prove2me | Theorems.hex_a3.hex_89.Thm_AHU_Hierarchy_theorem_11_1
-- name    : AHU.Hierarchy.theorem_11_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:31.596237+00:00
-- url     : https://prove2.me/theorems/a389bb4e-e31e-581d-a2f5-f58c1601214e
-- title:
--   Theorem 11.1: the space hierarchy for deterministic Turing machines
-- statement:
--   Let $S_1(n)\ge n$ and $S_2(n)\ge n$ be two space-constructible functions with $\inf_{n\to\infty} S_1(n)/S_2(n)=0$, where $\inf_{n\to\infty} f(n)$ is the limit as $n\to\infty$ of the greatest lower bound of $f(n),f(n+1),\dots$. Then there is a language $L$ accepted by a DTM of space complexity $S_2(n)$ but by no DTM of space complexity $S_1(n)$. Space is counted on every tape, the input tape included.
--
--   Differences from the source:
--   - encoding: inf_{n→∞} S₁(n)/S₂(n) = 0, the limit of the greatest lower bounds of the tails (p. 408) → Filter.liminf (fun n => (S₁ n : ℝ≥0∞) / S₂ n) atTop = 0; reason: in the complete lattice ℝ≥0∞ liminf is exactly the limit of the tail infima for every sequence (no junk value for an unbounded ratio); the single term n = 0, where S₂(0) may be 0, does not affect it
--   - generalization: 'a DTM of space complexity S(n)' (worst case over all inputs, pp. 30–31; or, as in §10.1 p. 367, over accepted inputs along an accepting computation) and 'there is a language L' → the accepting DTM has space complexity ≤ S₂(n) on every input of length n; every DTM excluded is only required to be of space complexity S₁(n) on its accepted inputs (NDTM.HasSpaceComplexity); L is a language over {0,1}; reason: each part is the stronger of the two readings, so the Lean statement implies the book's under either definition; {0,1} is the alphabet of the book's proof (p. 407)
--   - encoding: space-constructible: some DTM given an input of length n marks the S(n)th square using no more than S(n) cells (pp. 368–369) → SpaceConstructible: a DTM on unary inputs writes a marker on cell S(n) − 1 of some tape and every head stays below cell S(n); reason: the condition depends only on n; cells are numbered from 0
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 11.1, p. 408

import Mathlib
import Definitions.hex_ac.hex_7e.Def_AHU_Hierarchy_NDTM

/-!
Theorem 11.1 (the space hierarchy for deterministic Turing machines) — Aho, Hopcroft & Ullman,
*The Design and Analysis of Computer Algorithms* (1974), p. 408.

"Let `S₁(n) ≥ n` and `S₂(n) ≥ n` be two space-constructible functions with
`inf_{n→∞} S₁(n)/S₂(n) = 0`.  Then there is a language `L` accepted by a DTM of space complexity
`S₂(n)` but by no DTM of space complexity `S₁(n)`."

* `inf_{n→∞} f(n)` is the book's lim inf (definition, p. 408): the limit of the greatest lower
  bound of `f(n), f(n+1), …`; it is computed in `ℝ≥0∞`, where `liminf` is that limit for every
  sequence (no junk value for unbounded ratios).
* The language is over the input alphabet `{0, 1}` (`Bool`), the alphabet of the book's proof.
* The DTM accepting `L` has space complexity at most `S₂(n)` on every input of length `n`
  (§1.6, pp. 30–31); the excluded DTMs are all multitape DTMs that are of space complexity `S₁(n)`
  even in the weaker sense of §10.1, p. 367 (only accepted inputs, along the accepting computation).
-/

namespace AHU.Hierarchy

open scoped ENNReal

/-- **Theorem 11.1** (p. 408). -/
theorem theorem_11_1 (S₁ S₂ : ℕ → ℕ) (hS₁ : ∀ n, n ≤ S₁ n) (hS₂ : ∀ n, n ≤ S₂ n)
    (hc₁ : AHU.NPComplete.SpaceConstructible S₁) (hc₂ : AHU.NPComplete.SpaceConstructible S₂)
    (hinf : Filter.liminf (fun n => (S₁ n : ℝ≥0∞) / (S₂ n : ℝ≥0∞)) Filter.atTop = 0) :
    ∃ L : Set (List Bool),
      (∃ M : NDTM Bool, M.IsDeterministic ∧ M.language = L ∧
        ∀ n, M.spaceComplexity n ≤ (S₂ n : ℕ∞)) ∧
      ∀ M : NDTM Bool, M.IsDeterministic → M.HasSpaceComplexity S₁ → M.language ≠ L := by sorry

end AHU.Hierarchy
