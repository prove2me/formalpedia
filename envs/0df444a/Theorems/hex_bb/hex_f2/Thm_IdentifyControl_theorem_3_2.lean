-- Prove2me | Theorems.hex_bb.hex_f2.Thm_IdentifyControl_theorem_3_2
-- name    : IdentifyControl.theorem_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:03.616073+00:00
-- url     : https://prove2.me/theorems/bbf2641e-0fb4-5e3f-81b4-4a81a84210ae
-- title:
--   Theorem 3.2 (corrected: subgradient cost class) — for convex $X$: controlling $\Leftrightarrow$ identifying $\Leftrightarrow$ $E\setminus S\in\mathcal A_X$
-- statement:
--   Let $E$ be finite, $X\subseteq\mathbb R^E$ convex, $\{x_0,\dots,x_k\}$ an affine basis of $X$ and $S\subseteq E$. The following are equivalent:
--
--   1. $S$ is a controlling set for $(X,\mathcal C)$, where $\mathcal C$ is the class of cost functions $c:X\to\mathbb R$ having a subgradient at every point of $X$;
--   2. $S$ is an identifying set for $X$;
--   3. $E\setminus S\in\mathcal A_X$, i.e. $\{x_i-x_0:i\in[k]\}\cup\{\chi_e:e\in E\setminus S\}$ is linearly independent.
--
--   The printed theorem takes $\mathcal C$ to be all convex cost functions; then (ii) ⇒ (i) fails: for $E=\{1\}$, $X=[0,1]$, $c(x)=-\sqrt x$ and $S=E$, the point $x^*=0$ minimizes $-\sqrt x+\gamma x$ over $[0,1]$ for no $\gamma$. The class used here is the one the paper's proof uses.
--
--   Differences from the source:
--   - correction: C is the set of convex cost functions → C is the class of cost functions with a subgradient at every point of X; reason: as printed, (ii) ⇒ (i) is false: E = {1}, X = [0,1], c(x) = −√x, S = E is identifying, but x* = 0 minimizes −√x + γx over [0,1] for no γ; the proof (p. 7, PDF 8) assumes 'when c is convex, then for all x ∈ X, the subdifferential ∂c(x) is non-empty', which is exactly membership in this class (it contains every restriction to X of a finite convex function on ℝ^E); the excluded functions are convex functions lacking a subgradient at a relative-boundary point of X, for which no set is controlling
--   - encoding: cost functions c : X → ℝ and tolls γ ∈ ℝ^S → functions (E → ℝ) → ℝ of which only the values on X are used, and γ : E → ℝ of which only the coordinates in S enter the objective; reason: every function on X extends to ℝ^E and every class used depends only on values on X; same instances
--   - reading: A_X for 'an affine basis {x_0,…,x_k}' of X, with A(F) a set of vectors → the equivalence for every affine basis xs : Fin (k+1) → ℝ^E of X, with A(F) the indexed family (a coincidence x_i − x_0 = χ_e counts as dependence); reason: the paper notes A_X is a matroid of rank |E| − k independent of the basis, which requires the indexed reading
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 3.2, p. 7 (PDF 8)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_d1.hex_7e.Def_IdentifyControl_AffineMatroid

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 3.2** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 3.2, p. 7 (PDF 8)), with
clause (i) corrected. Let `X ⊆ ℝ^E` be convex, `{x₀, …, x_k}` an affine basis of `X` and `S ⊆ E`.
The following are equivalent:
(i) `S` is controlling for `(X, C)`, where `C` is the class of cost functions with a subgradient at
every point of `X`;
(ii) `S` is identifying for `X`;
(iii) `E ∖ S ∈ A_X`, i.e. `{xᵢ − x₀ : i ∈ [k]} ∪ {χ_e : e ∈ E ∖ S}` is linearly independent.

**Formalization Note** Source correction: the printed (i) uses "the set of convex cost functions";
with that class (ii) ⇒ (i) is false (`E = {1}`, `X = [0, 1]`, `c(x) = −√x`, `S = E`, `x* = 0`:
`−√x + γx` is minimized at `0` for no `γ`), because a convex function need not have a subgradient
at a relative-boundary point, which the proof (p. 7 (PDF 8)) assumes. The class used is the class
the proof uses. `X` is non-empty because it has an affine basis; the statement holds for every
affine basis (`A_X` does not depend on the choice). -/
theorem theorem_3_2 {E : Type} [Fintype E] [DecidableEq E] (X : Set (E → ℝ)) (hX : Convex ℝ X)
    {k : ℕ} (xs : Fin (k + 1) → E → ℝ) (hxs : IsAffineBasisOf X xs) (S : Finset E) :
    (IsControlling X (subgradCosts X) S ↔ IsIdentifying X S) ∧
      (IsIdentifying X S ↔ InAX xs (Finset.univ \ S)) := by sorry

end IdentifyControl
