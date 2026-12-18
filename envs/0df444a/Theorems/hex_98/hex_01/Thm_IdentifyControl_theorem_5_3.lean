-- Prove2me | Theorems.hex_98.hex_01.Thm_IdentifyControl_theorem_5_3
-- name    : IdentifyControl.theorem_5_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:06.614791+00:00
-- url     : https://prove2.me/theorems/98011389-8c38-5ecc-8bd5-16a221f94ed1
-- title:
--   Theorem 5.3 — matroid bases and non-decreasing costs: controlling $\Leftrightarrow$ identifying $\Leftrightarrow$ $|S\cap C|\ge|C|-1$ on circuits
-- statement:
--   Let $M=(E,\mathcal I)$ be a matroid on a finite set $E$, $X$ the set of incidence vectors of the bases of $M$ and $\mathcal C$ the class of non-decreasing cost functions. For $S\subseteq E$ the following are equivalent:
--
--   1. $S$ is controlling for $(X,\mathcal C)$;
--   2. $S$ is identifying for $X$;
--   3. $|S\cap C|\ge|C|-1$ for every circuit $C$ of $M$.
--
--   Differences from the source:
--   - encoding: cost functions c : X → ℝ and tolls γ ∈ ℝ^S → functions (E → ℝ) → ℝ of which only the values on X are used, and γ : E → ℝ of which only the coordinates in S enter the objective; reason: every function on X extends to ℝ^E and every class used depends only on values on X; same instances
--   - encoding: a matroid M = (E, I) and its circuits → Mathlib's Matroid E with ground set all of E; circuits are M.IsCircuit (minimal dependent sets), as finite sets; |C| − 1 read in ℤ; reason: Lean convention; circuits are non-empty so ℤ and ℕ agree
--   - reading: non-decreasing cost functions c : X → ℝ → functions on ℝ^E monotone for the componentwise order; reason: on the antichain X every function non-decreasing on X extends to a monotone function on ℝ^E, so the restrictions to X are the same class
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 5.3, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_74.hex_e8.Def_IdentifyControl_Polymatroid

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 5.3** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 5.3, p. 16 (PDF 17)). Let
`M = (E, I)` be a matroid, `X` the set of incidence vectors of bases of `M` and `C` the class of
non-decreasing cost functions. Then the following are equivalent:
(i) `S` is controlling for `(X, C)`;
(ii) `S` is identifying for `X`;
(iii) `|S ∩ C| ≥ |C| − 1` for all circuits `C` of `M`.

**Formalization Note** `M` is Mathlib's `Matroid E` with ground set all of the finite type `E`;
circuits are `M.IsCircuit` (minimal dependent sets), finite because `E` is. `|C| − 1` is read in
`ℤ` (circuits are non-empty). Non-decreasing means monotone for the componentwise order on
`ℝ^E`. -/
theorem theorem_5_3 {E : Type} [Fintype E] [DecidableEq E] (M : Matroid E)
    (hM : M.E = Set.univ) (S : Finset E) :
    (IsControlling (basesX M) monotoneCosts S ↔ IsIdentifying (basesX M) S) ∧
      (IsIdentifying (basesX M) S ↔
        ∀ C : Finset E, M.IsCircuit (C : Set E) → (C.card : ℤ) - 1 ≤ ((S ∩ C).card : ℤ)) := by sorry

end IdentifyControl
