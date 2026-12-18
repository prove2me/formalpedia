-- Prove2me | Theorems.hex_a3.hex_f4.Thm_CreativeOwnership_proposition_3
-- name    : CreativeOwnership.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:41.516894+00:00
-- url     : https://prove2.me/theorems/a3f4faca-ae15-5bf7-87c2-a8ea75c8d81f
-- title:
--   Proposition 3 — effect of a new creation on the permissible set (corrected: $p_g(\emptyset) = g(\emptyset)$)
-- statement:
--   Fix a generator $g$ on $\mathbb R^d$, a corpus $C$ and a creation $c \notin C$. Exactly one of $c \in p_g(C)$, $c \in v_g(C)$, $c \notin g(C)$ holds, where $v_g(C) = \bigcup_{c'\in C}\big(g(C)\setminus g(C\setminus\{c'\})\big)$; moreover (1) if $c \in p_g(C)$ then $p_g(C) = p_g(C\cup\{c\})$; (2) if $c \in v_g(C)$ then $p_g(C) \subsetneq p_g(C\cup\{c\})$; (3) if $c \notin g(C)$ then $p_g(C) \subseteq p_g(C\cup\{c\})$. Finally, both cases of (3) occur: for every $d \ge 1$ there are, for the convex hull generator, a corpus $C$ and a non-generable $c \notin C$ with $p_g(C) = p_g(C\cup\{c\})$, and another such pair with $p_g(C) \subsetneq p_g(C\cup\{c\})$.
--
--   Differences from the source:
--   - correction: p_g(C) := ⋂_{c∈C} g(C∖{c}) (Definition 4, p. 12), so p_g(∅) = R^d → p_g(C) := g(C) ∩ ⋂_{c∈C} g(C∖{c}), so p_g(∅) = g(∅); reason: boundary convention taken from the prose on p. 12 ('creations that can be generated under g from C, and that would still be generable…') and the proof of Proposition 3 on p. 32 ('p_g(C ∪ {c}) = g(C) ∩ ⋂…'); identical for every nonempty C. The printed definition makes the statement false at C = ∅: for g = g_conv, ∅ ⊆ {0} but p_g(∅) = R^d ⊄ p_g({0}) = conv(∅) = ∅, and c = 0 ∈ p_g(∅) while p_g(∅) = R^d ≠ p_g({0}) = ∅
--   - reading: 'with equality or strict inclusion both possible' (shown by Example 8 in R^2 with g_conv) → for every d ≥ 1, instances with g = g_conv on R^d of both equality and strict inclusion; reason: the claim is existential; Example 8 gives d = 2 witnesses with g_conv. At d = 0 strict inclusion is impossible for every generator (c ∉ g(C) forces C = ∅ and then p_g({c}) = g(∅) = p_g(∅)), so the claim is read for d ≥ 1; C = {0}, c = e_1 and C = {0, e_1}, c = 2e_1 work in every such d
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Proposition 3, p. 18 (PDF 18); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible

namespace CreativeOwnership

/-- Proposition 3 (arXiv:2602.12270v1, pp. 18–19). First part: for every generator `g` on `ℝ^d`,
corpus `C` and creation `c ∉ C`, exactly one of `c ∈ p_g(C)`, `c ∈ v_g(C)`, `c ∉ g(C)` holds, and
(1) `c ∈ p_g(C) → p_g(C) = p_g(C ∪ {c})`; (2) `c ∈ v_g(C) → p_g(C) ⊊ p_g(C ∪ {c})`;
(3) `c ∉ g(C) → p_g(C) ⊆ p_g(C ∪ {c})`. Second part ("with equality or strict inclusion both
possible"): for every `d ≥ 1` there are, for the convex hull generator, a corpus `C` and a
non-generable `c ∉ C` with `p_g(C) = p_g(C ∪ {c})`, and others with `p_g(C) ⊊ p_g(C ∪ {c})`. -/
theorem proposition_3 (d : ℕ) :
    (∀ (g : Generator (Creation d)) (C : Set (Creation d)) (c : Creation d), c ∉ C →
      ((c ∈ permissibleSet g C ∨ c ∈ violationSet g C ∨ c ∉ g C) ∧
        ¬ (c ∈ permissibleSet g C ∧ c ∈ violationSet g C) ∧
        ¬ (c ∈ permissibleSet g C ∧ c ∉ g C) ∧
        ¬ (c ∈ violationSet g C ∧ c ∉ g C)) ∧
      (c ∈ permissibleSet g C → permissibleSet g C = permissibleSet g (C ∪ {c})) ∧
      (c ∈ violationSet g C → permissibleSet g C ⊂ permissibleSet g (C ∪ {c})) ∧
      (c ∉ g C → permissibleSet g C ⊆ permissibleSet g (C ∪ {c}))) ∧
    (1 ≤ d →
      (∃ (C : Set (Creation d)) (c : Creation d), c ∉ C ∧ c ∉ gConv (Creation d) C ∧
        permissibleSet (gConv (Creation d)) C = permissibleSet (gConv (Creation d)) (C ∪ {c})) ∧
      (∃ (C : Set (Creation d)) (c : Creation d), c ∉ C ∧ c ∉ gConv (Creation d) C ∧
        permissibleSet (gConv (Creation d)) C ⊂ permissibleSet (gConv (Creation d)) (C ∪ {c}))) := by sorry

end CreativeOwnership
