-- Prove2me | Theorems.hex_cd.hex_81.Thm_CreativeOwnership_corollary_1
-- name    : CreativeOwnership.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:43.54063+00:00
-- url     : https://prove2.me/theorems/cd812391-f493-5761-831c-ec4546ce9ad8
-- title:
--   Corollary 1 — $|C| \ge d+2$ gives a nonempty permissible set for convex-valued $g$
-- statement:
--   For every convex-valued generator $g$ on $\mathbb R^d$ and every corpus $C \subseteq \mathbb R^d$, finite or infinite, with $|C| \ge d+2$ (cardinality as an extended natural number), the permissible set $p_g(C)$ is nonempty.
--
--   Differences from the source:
--   - encoding: p_g(C) := ⋂_{c∈C} g(C∖{c}) (Definition 4, p. 12) → p_g(C) := g(C) ∩ ⋂_{c∈C} g(C∖{c}); reason: the two agree on every nonempty corpus, and this statement only evaluates p_g on nonempty corpora (or only at n = 0, which does not affect a limit)
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Corollary 1, p. 17 (PDF 17); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible

namespace CreativeOwnership

/-- Corollary 1 (arXiv:2602.12270v1, p. 17): for every convex-valued generator `g` on `ℝ^d` and
every corpus `C` (finite or infinite) with `|C| ≥ d + 2`, the permissible set is nonempty. -/
theorem corollary_1 {d : ℕ} (g : Generator (Creation d)) (hg : IsConvexValued g)
    (C : Set (Creation d)) (hC : ((d + 2 : ℕ) : ℕ∞) ≤ C.encard) :
    (permissibleSet g C).Nonempty := by sorry

end CreativeOwnership
