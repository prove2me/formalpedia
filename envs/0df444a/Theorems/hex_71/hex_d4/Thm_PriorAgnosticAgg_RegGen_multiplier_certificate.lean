-- Prove2me | Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
-- name    : PriorAgnosticAgg.RegGen_multiplier_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:14:52.562486+00:00
-- url     : https://prove2.me/theorems/71d4c508-abdf-5583-b152-6da45ca13bc1
-- title:
--   Multiplier certificates for general minimax optimality; $R_{\mathrm{Gen}}(\sqrt{x_1x_2})=\tfrac14$
-- statement:
--   **Multiplier certificates for general minimax optimality, and the geometric mean.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures with unknown state values (Section 4.2); its minimax value is $\tfrac14$ (Corollary 4.2).
--
--   1. **Certificate principle.** Let $f:[0,1]^2\to[0,1]$ be Borel measurable, and let $\varphi:\mathbb R\to\mathbb R$ be Borel measurable and bounded on $[0,1]$. Suppose that for all $x_1,x_2\in[0,1]$
--   $$f(x_1,x_2)^2\le\tfrac14-\varphi(x_1)\,x_1-\varphi(x_2)\,x_2,\qquad \bigl(1-f(x_1,x_2)\bigr)^2\le\tfrac14+\varphi(x_1)(1-x_1)+\varphi(x_2)(1-x_2).$$
--   Equivalently, $(f(x_1,x_2)-q)^2\le\tfrac14+\varphi(x_1)(q-x_1)+\varphi(x_2)(q-x_2)$ for $q\in\{0,1\}$. Then $R_{\mathrm{Gen}}(f)\le\tfrac14$.
--   2. **Geometric mean.** The geometric mean is general-minimax:
--   $$R_{\mathrm{Gen}}\bigl(\sqrt{x_1x_2}\bigr)=\tfrac14 .$$
--
--   Part 1 turns minimax optimality on general structures into a two-variable inequality: $\varphi$ plays the role of a Lagrange multiplier for the constraint that each report is the conditional mean of the omniscient forecast. Part 2 uses the multiplier $\varphi(x)=\dfrac{1-2x}{1+4x-4x^2}$.
--
--   **Formalization Note** `IsAggFn f` says $f$ maps $[0,1]^2$ into $[0,1]$; the bound on $\varphi$ is `∀ x ∈ [0,1], |φ x| ≤ C`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 19, minimax value 1/4 on general structures); Lemma 2.1 (p. 7, regret simplification)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_multiplier_certificate :
    (∀ (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (C : ℝ), IsAggFn f → Measurable (Function.uncurry f) →
      Measurable φ → (∀ x ∈ Set.Icc (0:ℝ) 1, |φ x| ≤ C) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        f x₁ x₂ ^ 2 ≤ 1 / 4 - φ x₁ * x₁ - φ x₂ * x₂ ∧
        (1 - f x₁ x₂) ^ 2 ≤ 1 / 4 + φ x₁ * (1 - x₁) + φ x₂ * (1 - x₂)) →
      RegGen.{u} f ≤ ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (x₁ * x₂)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
