-- Prove2me | Theorems.hex_72.hex_15.Thm_IdentifyControl_theorem_5_1
-- name    : IdentifyControl.theorem_5_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:56.201577+00:00
-- url     : https://prove2.me/theorems/72150f42-443e-59f0-a5be-58e7bb46daec
-- title:
--   Theorem 5.1 (corrected: subgradient cost class) — for $X=B(f)$: controlling $\Leftrightarrow$ identifying $\Leftrightarrow$ $|S\cap E_i|\ge|E_i|-1$
-- statement:
--   Let $f$ be a polymatroid rank function on the finite set $E$, $X=B(f)$, and let $\{E_1,\dots,E_k\}$ be the partition of $E$ into the connected components of the polymatroid. For $S\subseteq E$ the following are equivalent:
--
--   1. $S$ is controlling for $(X,\mathcal C)$, $\mathcal C$ the class of cost functions with a subgradient at every point of $X$;
--   2. $S$ is identifying for $X$;
--   3. $|S\cap E_i|\ge|E_i|-1$ for all $i\in[k]$.
--
--   The printed theorem takes $\mathcal C$ to be all convex functions; then (ii) ⇒ (i) fails: $E=\{1,2\}$, $f(T)=\min(|T|,1)$, $B(f)=\{(\tau,1-\tau):\tau\in[0,1]\}$, $c(x)=-\sqrt{x_1}$, $S=E$, $x^*=(0,1)$.
--
--   Differences from the source:
--   - correction: C is the set of convex cost functions → C is the class of cost functions with a subgradient at every point of X; reason: as printed, (ii) ⇒ (i) is false: E = {1,2}, f(T) = min(|T|,1), B(f) = {(τ, 1−τ)}, c(x) = −√x₁, S = E is identifying, but x* = (0,1) minimizes −√x₁ + γ·x for no γ; the proof (p. 7, PDF 8) assumes 'when c is convex, then for all x ∈ X, the subdifferential ∂c(x) is non-empty', which is exactly membership in this class (it contains every restriction to X of a finite convex function on ℝ^E); the excluded functions are convex functions lacking a subgradient at a relative-boundary point of X, for which no set is controlling
--   - encoding: cost functions c : X → ℝ and tolls γ ∈ ℝ^S → functions (E → ℝ) → ℝ of which only the values on X are used, and γ : E → ℝ of which only the coordinates in S enter the objective; reason: every function on X extends to ℝ^E and every class used depends only on values on X; same instances
--   - encoding: the partition {E_1, …, E_k} induced by the connected components, and |S ∩ E_i| ≥ |E_i| − 1 for i ∈ [k] → the components are the classes componentOf f e of the relation 'every separator containing e contains e′', and the inequality is required for the class of every e ∈ E, read in ℤ; reason: these classes are exactly the parts of the paper's unique partition (each part is a separator; every separator is a union of parts), so every part is covered; parts are non-empty so ℤ and ℕ agree
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 5.1, p. 15 (PDF 16)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_74.hex_e8.Def_IdentifyControl_Polymatroid
import Definitions.hex_7a.hex_5f.Def_PolyContract_IsRankFunction

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 5.1** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 5.1, p. 15 (PDF 16)), with
clause (i) corrected. Let `X = B(f)` for a polymatroid rank function `f` and let
`{E₁, …, E_k}` be the partition of `E` induced by the connected components. Then the following are
equivalent:
(i) `S` is controlling for `(X, C)`, `C` the class of cost functions with a subgradient at every
point of `X`;
(ii) `S` is identifying for `X`;
(iii) `|S ∩ Eᵢ| ≥ |Eᵢ| − 1` for all `i ∈ [k]`.

**Formalization Note** Source correction: the printed (i) uses "the set of convex functions"; then
(ii) ⇒ (i) is false (`E = {1, 2}`, `f(T) = min(|T|, 1)`, `B(f) = {(τ, 1 − τ) : τ ∈ [0, 1]}`,
`c(x) = −√x₁`, `S = E`, `x* = (0, 1)`), for the reason recorded at Theorem 3.2; the class used is
the one the proof uses. The rank function is the published `PolyContract.IsRankFunction`
(submodular, normalized, monotone; nonnegativity follows). The parts `Eᵢ` are the classes
`componentOf f e` (`e ∈ E`), and (iii) is required of each of them; `|Eᵢ| − 1` is read in `ℤ`
(for the parts, which are non-empty, it is the same in `ℕ`). -/
theorem theorem_5_1 {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf : PolyContract.IsRankFunction f) (S : Finset E) :
    (IsControlling (baseP f) (subgradCosts (baseP f)) S ↔ IsIdentifying (baseP f) S) ∧
      (IsIdentifying (baseP f) S ↔
        ∀ e : E, ((componentOf f e).card : ℤ) - 1 ≤ ((S ∩ componentOf f e).card : ℤ)) := by sorry

end IdentifyControl
