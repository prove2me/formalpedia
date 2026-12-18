-- Prove2me | Theorems.hex_b4.hex_74.Thm_IdentifyControl_corollary_3_6
-- name    : IdentifyControl.corollary_3_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:12.495888+00:00
-- url     : https://prove2.me/theorems/b4742400-ef6e-5e2a-b2c6-e509169495c7
-- title:
--   Corollary 3.6 — for $X\subseteq\{0,1\}^E$ and non-degenerate $(X,\mathcal C)$: identifying $\Leftrightarrow$ controlling
-- statement:
--   Let $E$ be a finite ground set, $X\subseteq\{0,1\}^E$ non-empty and $\mathcal C$ a set of cost functions such that $(X,\mathcal C)$ is non-degenerate. Then $S\subseteq E$ is identifying for $X$ if and only if it is controlling for $(X,\mathcal C)$.
--
--   Differences from the source:
--   - encoding: cost functions c : X → ℝ and tolls γ ∈ ℝ^S → functions (E → ℝ) → ℝ of which only the values on X are used, and γ : E → ℝ of which only the coordinates in S enter the objective; reason: every function on X extends to ℝ^E and every class used depends only on values on X; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Corollary 3.6, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

namespace IdentifyControl

/-- **Corollary 3.6** (Klimm and Matuschke, arXiv:2602.16311v1, Corollary 3.6, p. 9 (PDF 10)). Let
`E` be a finite ground set, `X ⊆ {0, 1}^E` and `C` a set of cost functions such that `(X, C)` is
non-degenerate. Then `S ⊆ E` is identifying if and only if it is controlling for `X` and `C`.

**Formalization Note** `X` is non-empty (standing assumption, §2, p. 5 (PDF 6)). -/
theorem corollary_3_6 {E : Type} [Fintype E] (X : Set (E → ℝ)) (hne : X.Nonempty)
    (hX : IsBinary X) (C : Set ((E → ℝ) → ℝ)) (hC : IsNonDegenerate X C) (S : Finset E) :
    IsIdentifying X S ↔ IsControlling X C S := by sorry

end IdentifyControl
