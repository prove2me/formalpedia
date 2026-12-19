-- Prove2me | Theorems.hex_5f.hex_86.Thm_ProperEqExtensive_Sec2_rational_approx
-- name    : ProperEqExtensive.Sec2.rational_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:13:52.117181+00:00
-- url     : https://prove2.me/theorems/5f86c55a-0544-5560-9e35-0d44cbe9dc87
-- title:
--   Rational profiles are dense: every profile is $\delta$-close to a rational one
-- statement:
--   Let $\Gamma$ be an extensive-form game in sequence form, and let $\operatorname{dist}(x,y)=\bigl(\sum_i\sum_{\sigma}(x_i[\sigma]-y_i[\sigma])^2\bigr)^{1/2}$ be the Euclidean distance between profiles. Every real profile can be approximated arbitrarily well by a rational one: for every profile $x$ and every $\delta>0$ there is a rational profile $q\in\prod_i\mathbb Q^{\Sigma_i}$ with
--
--   $$\operatorname{dist}(q,x)<\delta .$$
--
--   In Section 2.2.2 the approximate problem asks for a rational profile within distance $\delta$ of an exact normal-form proper equilibrium, whose coordinates may be irrational (they are algebraic in general). Density of rational profiles shows that every instance of this problem has a solution: take an exact equilibrium (which exists) and round each coordinate to a nearby rational.
--
--   **Formalization Note** The rational profile is embedded by `EFG.ofRat`, and the distance is `EFG.profDist`. The proof uses $\operatorname{dist}(x,y)\le\sum_i\sum_\sigma|x_i[\sigma]-y_i[\sigma]|$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.2, p. 6 (PDF p. 8): delta-near equilibria with rational outputs.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem rational_approx (Γ : EFG) (x : Γ.Profile) (δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ∀ i : Fin Γ.n, Fin (Γ.T i).m → ℚ, Γ.profDist (Γ.ofRat q) x < δ := by sorry

end ProperEqExtensive.Sec2
