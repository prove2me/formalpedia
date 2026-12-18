-- Prove2me | Theorems.hex_a7.hex_fe.Thm_IdentifyControl_lemma_3_1
-- name    : IdentifyControl.lemma_3_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:05.330658+00:00
-- url     : https://prove2.me/theorems/a7feace9-704d-5630-b8d8-d583b9cfbd3c
-- title:
--   Lemma 3.1 — for non-degenerated $(X,\mathcal C)$ every controlling set is identifying
-- statement:
--   Let $E$ be finite, $X\subseteq\mathbb R^E$ non-empty and $\mathcal C$ a set of cost functions such that $(X,\mathcal C)$ is non-degenerated. If $S\subseteq E$ is controlling for $(X,\mathcal C)$, then $S$ is identifying for $X$.
--
--   Differences from the source:
--   - encoding: cost functions c : X → ℝ and tolls γ ∈ ℝ^S → functions (E → ℝ) → ℝ of which only the values on X are used, and γ : E → ℝ of which only the coordinates in S enter the objective; reason: every function on X extends to ℝ^E and every class used depends only on values on X; same instances
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Lemma 3.1, p. 6 (PDF 7)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

namespace IdentifyControl

/-- **Lemma 3.1** (Klimm and Matuschke, arXiv:2602.16311v1, Lemma 3.1, p. 6 (PDF 7)). Let `E` be
finite, `X ⊆ ℝ^E` and `C` a set of cost functions such that `(X, C)` is non-degenerated. If `S ⊆ E`
is controlling, then it is also identifying.

**Formalization Note** `X` is non-empty, the paper's standing assumption (§2, p. 5 (PDF 6)). -/
theorem lemma_3_1 {E : Type} [Fintype E] (X : Set (E → ℝ)) (hne : X.Nonempty)
    (C : Set ((E → ℝ) → ℝ)) (hC : IsNonDegenerate X C) (S : Finset E)
    (hS : IsControlling X C S) : IsIdentifying X S := by sorry

end IdentifyControl
