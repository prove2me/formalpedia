-- Prove2me | Theorems.hex_94.hex_25.Thm_OAI_Combinatorics_Sunflower_erdosRadoSunflower
-- name    : OAI.Combinatorics.Sunflower.erdosRadoSunflower
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-01T19:13:50.513605+00:00
-- url     : https://prove2.me/theorems/94252617-0e25-5c12-ab89-e6afe6b859fc
-- title:
--   Theorem 1.1 — the fixed-petal sunflower conjecture: more than $C_r^k$ distinct $k$-sets contain an $r$-sunflower
-- statement:
--   OpenAI, p. 1: “**Theorem 1.1.** For each integer $r \ge 3$ there is a constant $B_r$ such that every family of distinct sets of size at most $k$ containing no $r$-sunflower has at most $B_r^k$ members, for every integer $k \ge 1$. In particular $M_r(k) \le B_r^k$. With logarithms to base two, one may take $B_r = 2^{CH^4L^{5/2}}$, $H = \log_2(2r)$, $L = \log_2(2H)$, where $C$ is an absolute constant.” The paper defines the configuration on the same page: “More precisely, distinct sets $A_1, \dots, A_r$ form an $r$-sunflower if $A_i \cap A_j = C$ for every $i \ne j$.” (The letter $C$ in that sentence is the core of the sunflower, not the absolute constant of the theorem.)
--
--   The statement: for every natural number $r \ge 3$ there is a natural number $C \ge 1$ such that, for every natural number $k$, every type $\alpha$ and every finite family $F$ of finite subsets of $\alpha$: if every member of $F$ has exactly $k$ elements and $F$ has more than $C^k$ members, then there are a subfamily $G \subseteq F$ with exactly $r$ members and a finite set $K \subseteq \alpha$ with $A \cap B = K$ for all distinct $A, B \in G$. The number $C$ is chosen after $r$ and before $k$, $\alpha$ and $F$. The core $K$ may be empty. This is OpenAI's comparator statement `OAI.Combinatorics.Sunflower.erdosRadoSunflower`; here $C$ plays the role of the paper's $B_r$.
--
--   *Formalization note.* The statement differs from the printed Theorem 1.1 as follows. First, it asserts only that some base exists for each $r$: the printed value $B_r = 2^{CH^4L^{5/2}}$, with $H = \log_2(2r)$, $L = \log_2(2H)$ and an absolute constant, is not part of it, so nothing is said about how the base depends on $r$. Second, it concerns finite families whose members have exactly $k$ elements, while the theorem allows sets of size at most $k$; the paper says on p. 1: “The formulation for sets of size at most $k$ follows from the uniform one by padding each set to size $k$ with new elements private to that set. Padding preserves all pairwise intersections.” Third, the base is a natural number $C \ge 1$ rather than an unspecified constant $B_r$. Fourth, it is worded as the existence of a sunflower in any family with more than $C^k$ members, where the theorem bounds the size of a family containing no $r$-sunflower, and the notation $M_r(k)$ does not appear. Finally, $k$ ranges over all natural numbers, including $k = 0$, where the theorem takes $k \ge 1$.
-- source:
--   OpenAI, An exponential bound for sunflowers, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf, p. 1, Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Sunflower.lean (result family 379), Apache License 2.0

import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card

open scoped Classical

universe u

namespace OAI.Combinatorics.Sunflower

theorem erdosRadoSunflower (r : ℕ) (hr : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
      (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  sorry

end OAI.Combinatorics.Sunflower
