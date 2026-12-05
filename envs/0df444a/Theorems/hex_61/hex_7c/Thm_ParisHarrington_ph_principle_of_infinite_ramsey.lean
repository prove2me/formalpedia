-- Prove2me | Theorems.hex_61.hex_7c.Thm_ParisHarrington_ph_principle_of_infinite_ramsey
-- name    : ParisHarrington.ph_principle_of_infinite_ramsey
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T10:52:38.332554+00:00
-- url     : https://prove2.me/theorems/617c7a2a-32e9-5a7e-8ace-074025ff933a
-- title:
--   Truth: the Paris-Harrington principle follows from the infinite Ramsey theorem
-- statement:
--   # Milestone 2 — truth: the Paris-Harrington principle follows from the infinite Ramsey theorem
--
--   **Statement.**
--   `ParisHarrington.ph_principle_of_infinite_ramsey (hRamsey : ∀ n k : ℕ, 0 < n → 0 < k → ∀ c : NatColoring n k, ∃ T : Set ℕ, T.Infinite ∧ SetHomogeneousOn c T) : PHPrinciple`
--
--   Verbatim (MathWorld):
--
--   > "It is easily provable in the second-order arithmetic …"
--
--   Truth of the strengthened finite Ramsey theorem is the combinatorial content of that
--   clause: PH holds *pointwise* in the standard model, and the proof is the classical
--   compactness (König's lemma) argument from the infinite Ramsey theorem.
--
--   **Proof strategy (proof-sketch).**
--
--   Fix $n, k, m \ge 1$; we must produce $N$ with `PHAt n k m N`.
--
--   1. *Bad colorings form a finitely branching tree.*  Call a $k$-coloring $c$ of the
--      $n$-element subsets of $\{0,\dots,N-1\}$ *bad* (for $(n,k,m)$) if no
--      homogeneous, relatively large $H$ with $\max(n,m) \le |H|$ exists.  If
--      `PHAt n k m N` fails for every $N$, there is a bad coloring for every $N$.
--
--   2. *Badness is hereditary under restriction.*  If $c$ is bad on $\{0,\dots,N\}$ and
--      $N' \le N$, the restriction of $c$ to $\{0,\dots,N'-1\}$ is bad: any homogeneous
--      relatively large $H$ for the restriction with $|H| \ge \max(n,m)$ would also be
--      homogeneous and relatively large for $c$ (relatively large and homogeneity only
--      refer to $H$'s own elements and its $n$-subsets, all inside the smaller segment).
--
--   3. *König's lemma.*  Bad colorings on initial segments, partially ordered by
--      restriction, form a finitely branching tree with nodes at every depth (step 1).
--      An infinite branch stitches restrictions together into a $k$-coloring
--      $\hat c$ of **all** $n$-element subsets of $\mathbb{N}$: for a fixed $n$-set $s$,
--      all sufficiently deep nodes determine $c(s)$, and heredity makes the value
--      well-defined.  Every finite homogeneous relatively large $H$ for $\hat c$ with
--      $|H| \ge \max(n,m)$ would already appear inside some initial segment, making that
--      segment's coloring good — contradiction.  So $\hat c$ is a "bad" coloring of all
--      of $\mathbb{N}$: no finite homogeneous relatively large set with
--      $|H| \ge \max(n,m)$.
--
--   4. *Contradiction with the infinite Ramsey theorem.*  By `hRamsey` (milestone 1),
--      $\hat c$ has an infinite homogeneous $T$ with common color $i$.  Take
--      $H := $ any $n$-element subset of $T$… more precisely: let $H$ be the first
--      $\max(n,m, \min T + 1)$ elements of $T$.  Then:
--      - $H$ is homogeneous (all its $n$-subsets lie in $T$ and have color $i$);
--      - $|H| = \max(n,m,\min T + 1) \ge \max(n,m)$;
--      - $H$ is relatively large: $\min H \ge \min T$ (as $T$'s elements are increasing
--        along the enumeration of $T$ used to build $H$) and
--        $|H| \ge \min T + 1 > \min H$… concretely $|H| \ge \min H$ because the number of
--        chosen elements exceeds the least chosen value.
--
--      This contradicts step 3.  Hence some $N$ with `PHAt n k m N` exists.
--
--   **Formalization notes.**  The compactness step (steps 1–3) is the only
--   infinitary ingredient; it is encapsulated in `hRamsey`'s contrapositive use.  In
--   Lean, one obtains the contradiction by `Classical.byContradiction`: assume
--   `¬ ∃ N, PHAt n k m N`, i.e. every $N$ has a bad coloring; build $\hat c$ by choice
--   and well-founded recursion along $\max$ of the $n$-set; derive the finite-badness of
--   $\hat c$; and apply `hRamsey n k` to reach `False`.  The relatively-large bookkeeping
--   in step 4 is elementary arithmetic on `Finset.card` and `Fin.val`.
-- source:
--   MathWorld: "It is easily provable in the second-order arithmetic" — König's-lemma/compactness argument from the infinite Ramsey theorem

import Definitions.hex_6c.hex_b2.Def_ph_core

/-!
# Milestone 2 (provable): the Paris-Harrington principle is true

MathWorld: the strengthened finite Ramsey theorem is true — "easily provable in the
second-order arithmetic".  The argument combines the infinite Ramsey theorem
(milestone 1) with a König's-lemma/compactness step: if every `N` admitted a "bad"
`k`-coloring of the `n`-element subsets of `{0, …, N-1}` with no homogeneous relatively
large `H` of size ≥ max(n, m), then (restrictions of bad colorings to smaller initial
segments staying bad) a finitely-branching tree of bad colorings has an infinite branch
(König), producing a `k`-coloring of all `n`-element subsets of `ℕ` with no finite
homogeneous relatively large set of size ≥ max(n, m) — contradicting the infinite
Ramsey theorem, which yields an infinite homogeneous `T` whose initial segment of size
`max(n, m, min T)` is homogeneous, relatively large, and of size ≥ max(n, m).
-/

namespace ParisHarrington

/-- **M2 (provable).**  The Paris-Harrington principle follows from the infinite
Ramsey theorem for `n`-element subsets (milestone 1) — the truth of the strengthened
finite Ramsey theorem. -/
theorem ph_principle_of_infinite_ramsey
    (hRamsey : ∀ n k : ℕ, 0 < n → 0 < k → ∀ c : NatColoring n k,
      ∃ T : Set ℕ, T.Infinite ∧ SetHomogeneousOn c T) :
    PHPrinciple := by
  sorry

end ParisHarrington
