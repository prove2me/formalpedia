-- Prove2me | Theorems.hex_6b.hex_5c.Thm_FairCoreImputations_theorem_3
-- name    : FairCoreImputations.theorem_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:37:00.07459+00:00
-- url     : https://prove2.me/theorems/6b5c8d9c-9ab6-54ed-bd84-fa8a730695fa
-- title:
--   Theorem 3 (Shapley–Shubik) — the core is a distributive lattice with extremes (u^h, v^l) and (u^l, v^h)
-- statement:
--   Order core imputations by $(u,v)\le(u',v')$ iff $u_i\ge u'_i$ for all $i\in U$. Then: (1) on the core, $(u,v)\le(u',v')$ implies $v_j\le v'_j$ for all $j$; (2) the meet $(\max(u,u'),\min(v,v'))$ and the join $(\min(u,u'),\max(v,v'))$ of two core imputations are core imputations; (3) they are the greatest lower and least upper bounds in the core; (4) the lattice is distributive; (5) there are core imputations $(u^h,v^l)$ and $(u^l,v^h)$, where $u^h_i$, $u^l_i$ ($v^h_j$, $v^l_j$) are the highest and lowest profits of $i$ ($j$) over the core, and they are the least and the greatest element of the core.
--
--   Differences from the source:
--   - reading: the core forms a distributive lattice; its two extreme imputations are (u^h, v^l) and (u^l, v^h) → the order property, closure under meet and join, glb/lub, distributivity, and attained extremes (IsGreatest/IsLeast) forming core imputations that are the least and greatest elements; reason: spells out 'distributive lattice' and 'extreme imputations' clause by clause; the meet's v-part is the coordinatewise min, forced by the order
--   - generalization: weights w : E → Q+ and rational imputations (footnote 6) → real weights a i j ≥ 0 and real payoffs; reason: every rational instance is a real one; the claim does not use rationality, so it specializes to the source
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 3, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 3,
p. 7 (PDF 8) (Shapley and Shubik [SS71]): under the partial order `(u, v) ≤ (u', v')` iff
`u_i ≥ u'_i` for all `i ∈ U`, the core of the assignment game forms a distributive lattice; its
two extreme imputations are `(u^h, v^l)` and `(u^l, v^h)`.

**Formalization Note.** Conclusions, in order: (1) on the core, `(u, v) ≤ (u', v')` forces
`v_j ≤ v'_j` for every `j` (the text before Theorem 3), which makes the order antisymmetric;
(2) the meet (bigger `u_i`, smaller `v_j`) and the join (smaller `u_i`, bigger `v_j`) of two core
imputations are core imputations; (3) the meet is the greatest lower bound and the join the
least upper bound in the core; (4) distributivity; (5) there are core imputations `pH`, `pL`
with `pH.1 i = u^h_i` the highest and `pH.2 j = v^l_j` the lowest core profit, and `pL` the
reverse `(u^l, v^h)`; they are the least and the greatest element of the core. -/
theorem theorem_3 {U V : Type*} [Fintype U] [Fintype V] (a : U → V → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) :
    (∀ p ∈ core a, ∀ q ∈ core a, coreLE p q → ∀ j, p.2 j ≤ q.2 j) ∧
    (∀ p ∈ core a, ∀ q ∈ core a, coreMeet p q ∈ core a ∧ coreJoin p q ∈ core a) ∧
    (∀ p ∈ core a, ∀ q ∈ core a,
      coreLE (coreMeet p q) p ∧ coreLE (coreMeet p q) q ∧
      (∀ r ∈ core a, coreLE r p → coreLE r q → coreLE r (coreMeet p q)) ∧
      coreLE p (coreJoin p q) ∧ coreLE q (coreJoin p q) ∧
      (∀ r ∈ core a, coreLE p r → coreLE q r → coreLE (coreJoin p q) r)) ∧
    (∀ p ∈ core a, ∀ q ∈ core a, ∀ r ∈ core a,
      coreMeet p (coreJoin q r) = coreJoin (coreMeet p q) (coreMeet p r)) ∧
    (∃ pH ∈ core a, ∃ pL ∈ core a,
      (∀ i, IsGreatest {x | ∃ q ∈ core a, q.1 i = x} (pH.1 i)) ∧
      (∀ j, IsLeast {x | ∃ q ∈ core a, q.2 j = x} (pH.2 j)) ∧
      (∀ i, IsLeast {x | ∃ q ∈ core a, q.1 i = x} (pL.1 i)) ∧
      (∀ j, IsGreatest {x | ∃ q ∈ core a, q.2 j = x} (pL.2 j)) ∧
      ∀ q ∈ core a, coreLE pH q ∧ coreLE q pL) := by sorry

end FairCoreImputations
