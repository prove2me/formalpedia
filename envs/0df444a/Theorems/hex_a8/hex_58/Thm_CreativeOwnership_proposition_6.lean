-- Prove2me | Theorems.hex_a8.hex_58.Thm_CreativeOwnership_proposition_6
-- name    : CreativeOwnership.proposition_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:51.067137+00:00
-- url     : https://prove2.me/theorems/a858ff69-380a-5af6-ab58-a71d4149ecd7
-- title:
--   Proposition 6 — convex-valued ⇔ $g = g_{conv}\circ g$ ⇔ $g = g\circ g_{conv}$
-- statement:
--   For every generator $g$ on $\mathbb R^d$ (a closure operator on subsets of $\mathbb R^d$), the following are equivalent: (1) $g$ is convex-valued; (2) $g = g_{conv}\circ g$; (3) $g = g\circ g_{conv}$, where $g_{conv}(C) = \operatorname{conv}(C)$. The Lean statement gives the two equivalences (1)⇔(2) and (1)⇔(3) as equalities of maps on sets.
--
--   Differences from the source:
--   - reading: a corpus is a (Borel measurable) subset of R^d and a generator maps corpora to corpora → a generator is a closure operator on all subsets of R^d (`ClosureOperator (Set (Creation d))`); reason: the paper applies g to sets it never shows to be Borel (p_g(C), conv(C)); a generator on Borel corpora extends to all subsets by g~(S) = ⋂{g(B) : B Borel, S ⊆ B}, which is again a closure operator, agrees with g on Borel corpora and keeps convex-valuedness
-- source:
--   arXiv:2602.12270v1, Proposition 6, p. 28 (PDF 28); Liang and Lu, Creative Ownership in the Age of AI, arXiv:2602.12270v1

import Mathlib
import Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator

namespace CreativeOwnership

/-- Proposition 6 (arXiv:2602.12270v1, p. 28): for every generator `g` on `ℝ^d`, the following are
equivalent: (1) `g` is convex-valued; (2) `g = g_conv ∘ g`; (3) `g = g ∘ g_conv`. Stated as the two
equivalences (1) ⇔ (2) and (1) ⇔ (3). -/
theorem proposition_6 {d : ℕ} (g : Generator (Creation d)) :
    (IsConvexValued g ↔ ⇑g = ⇑(gConv (Creation d)) ∘ ⇑g) ∧
      (IsConvexValued g ↔ ⇑g = ⇑g ∘ ⇑(gConv (Creation d))) := by sorry

end CreativeOwnership
