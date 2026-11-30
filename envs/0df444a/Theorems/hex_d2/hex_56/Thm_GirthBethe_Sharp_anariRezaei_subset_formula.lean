-- Prove2me | Theorems.hex_d2.hex_56.Thm_GirthBethe_Sharp_anariRezaei_subset_formula
-- name    : GirthBethe.Sharp.anariRezaei_subset_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:47.796762+00:00
-- url     : https://prove2.me/theorems/d256843b-9c3d-58de-b088-e40f7e81e846
-- title:
--   Subset formula for the Anari–Rezaei functional $F$
-- statement:
--   Let $\iota$ be a finite index set with $d=|\iota|$ elements and let $q\in\mathbb R^{\iota}$. For a uniformly random ordering $\pi$ of $\iota$, the set of coordinates placed after a fixed $i$ equals a given $T\subseteq\iota\setminus\{i\}$ with probability $\frac{|T|!\,(d-1-|T|)!}{d!}$, and the suffix mass at the position of $i$ is $q_i+\sum_{j\in T}q_j$. Hence the Anari–Rezaei functional of Definition 2.8 satisfies
--
--   $$F(q)=\sum_{i\in\iota}q_i\sum_{T\subseteq\iota\setminus\{i\}}\frac{|T|!\,(d-1-|T|)!}{d!}\,\log\Big(q_i+\sum_{j\in T}q_j\Big)+H_c(q).$$
--
--   This form removes the orderings from the definition and is the basis for the zero-coordinate invariance of $F$ (Remark 2.9) and for the deletion identity of Lemma 5.1.
--
--   **Formalization Note** The identity is stated for an arbitrary real vector, with Lean's conventions $\log 0=0$; the weights are written with natural-number factorials cast to $\mathbb R$.
-- source:
--   Dong–Jain, Optimal girth-dependent bounds for the Bethe approximation of the permanent, STOC 2027 submission #705, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/705.pdf, p. 8, Definition 2.8 (rewriting the expectation over a uniformly random ordering)

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals

open Finset
namespace GirthBethe.Sharp

/-- Subset form of the Anari–Rezaei functional (Definition 2.8): for a uniformly random ordering, the set of coordinates after `i` equals a given `T ⊆ ι \ {i}` with probability `|T|! (d-1-|T|)! / d!`, so
`F(q) = ∑_i q_i ∑_{T ⊆ ι∖{i}} |T|!(d-1-|T|)!/d! · log(q_i + ∑_{j ∈ T} q_j) + Hc(q)`, `d = |ι|`. -/
theorem anariRezaei_subset_formula {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) :
    anariRezaei q =
      ∑ i, q i * ∑ T ∈ (univ.erase i).powerset,
          ((T.card.factorial * (Fintype.card ι - 1 - T.card).factorial : ℕ) /
              ((Fintype.card ι).factorial : ℕ) : ℝ) *
            Real.log (q i + ∑ j ∈ T, q j) +
        compEntropy q := by sorry

end GirthBethe.Sharp
