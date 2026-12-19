-- Prove2me | Theorems.hex_4a.hex_c2.Thm_ShapleyFair_lemma_2_6_v2
-- name    : ShapleyFair.lemma_2_6_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T16:48:59.724479+00:00
-- url     : https://prove2.me/theorems/4ac24c69-ed51-501d-acf3-59fbd52ec66e
-- title:
--   Lemma 2.6 — SVF implies proportionality and welfare approximation
-- statement:
--   For $n\ge1$, every valid instance in which the maximum defining the group welfare $f(S,y)$ in equation (1) exists for every nonempty coalition $S$ and every $y\in[0,1]^m$ (some split of $y$ among $S$ has welfare at least that of every other split), every $\alpha$ and every allocation in the bundle cube, if the allocation is $\alpha$-SVF, then it is $\alpha$-proportional and its social welfare is at least $f(N)/\alpha$.
--
--   Differences from the source:
--   - encoding: the maximum defining group welfare, including the first-arrival empty coalition → a real supremum with f(∅,y) = 0; reason: this is total on all Lean inputs and agrees with the source maximum on the stated instances.
--   - reading: equation (1) writes f(S, y) as a maximum; Section 2 imposes no continuity → hypothesis: for every nonempty S and every y in [0,1]^m some split of y among S has welfare at least that of every other split; reason: the printed max presupposes that it exists; continuous valuations (Section 3) satisfy it
--   - correction: (relative to the superseded formalization) the supremum is attained → a welfare-maximizing split exists; reason: the superseded predicate HasGroupWelfareMaxima only asked that the real number sup be the welfare of some split, and a real supremum of an unbounded set is 0 in Lean, so it held for some unbounded valuations with no maximum, for which the lemma fails
--
--   **Formalization Note.** This statement supersedes `ShapleyFair.lemma_2_6`, which is false as formalized. Its hypothesis `HasGroupWelfareMaxima I` is replaced by the existence of a genuine welfare-maximizing split for every nonempty coalition and every resource vector in the cube; this implies `HasGroupWelfareMaxima I` and makes `groupWelfare` equal to the maximum of equation (1). Nothing else is changed.
-- source:
--   arXiv:2606.16743v1, Lemma 2.6, p. 7

import Definitions.hex_06.hex_4c.Def_ShapleyFair_ConcaveModel

noncomputable section

open scoped BigOperators

namespace ShapleyFair

/-- Lemma 2.6: SVF implies proportionality and the welfare guarantee.

**Formalization Note.** This supersedes `ShapleyFair.lemma_2_6`. The hypothesis `hmax` states
that the maximum in equation (1) exists: for every nonempty coalition `S` and every resource
vector `y ∈ [0,1]^m` some split of `y` among `S` has welfare at least that of every other
split. The superseded statement assumed `HasGroupWelfareMaxima I` instead, which only asks
that the real number `groupWelfare I S y` (a real supremum, equal to `0` when the split
welfares are unbounded) be the welfare of some split; that holds for some unbounded
valuations without any maximum existing. -/
theorem lemma_2_6_v2 {n m : ℕ} (hn : 0 < n) (I : Instance n m)
    (hI : I.Valid)
    (hmax : ∀ (S : Finset (Fin n)) (y : Bundle m), S.Nonempty → InCube y →
      ∃ z : Allocation n m, IsCoalitionAllocation S y z ∧
        ∀ z' : Allocation n m, IsCoalitionAllocation S y z' →
          ∑ i ∈ S, I.value i (z' i) ≤ ∑ i ∈ S, I.value i (z i))
    (α : ℝ) (x : Allocation n m)
    (hx : IsAllocation x) (hsvf : IsSVF I α x) :
    IsProportional I α x ∧
      ∑ i, I.value i (x i) ≥ coalitionValue I Finset.univ / α := by sorry

end ShapleyFair
