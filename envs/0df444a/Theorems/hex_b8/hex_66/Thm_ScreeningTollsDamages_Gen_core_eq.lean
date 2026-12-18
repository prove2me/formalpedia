-- Prove2me | Theorems.hex_b8.hex_66.Thm_ScreeningTollsDamages_Gen_core_eq
-- name    : ScreeningTollsDamages.Gen.core_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:57:02.134736+00:00
-- url     : https://prove2.me/theorems/b8668851-4148-549d-bc0b-db4dba9a6acc
-- title:
--   Uniqueness: equal welfare forces the toll utilities
-- statement:
--   Let $g$ be continuous and non-negative on $[0,L]^2$ and strictly positive on $(0,L)^2$, with measure $G$, and suppose the inverse anti-hazard ratios
--   $$R_A(a,b)=\frac{\int_0^a g(t,b)\,dt}{g(a,b)},\qquad R_B(a,b)=\frac{\int_0^b g(a,t)\,dt}{g(a,b)}$$
--   satisfy the condition of Theorem 1 on $(0,L)^2$: each is non-decreasing in both arguments, and strictly increasing either in its own variable or (where the ratio is not identically zero) in the conditioning variable. Let $(c_A^*,c_B^*)$ be market-clearing tolls and let $U_A,U_B$ be convex, non-decreasing, $1$-Lipschitz on $[0,L]$ with $U_A(0)=U_B(0)=0$ satisfying the three supply bounds
--   $$G\{U_B<U_A\}\le s_A,\quad G\{U_A<U_B\}\le s_B,\quad G\{\max(U_A,U_B)>0\}\le s_A+s_B.$$
--   If the welfare $\int g\max\{U_A(a),U_B(b)\}$ is at least the welfare $\int g\max\{(a-c_A^*)_+,(b-c_B^*)_+\}$ of the market-clearing toll mechanism, then
--   $$U_A(a)=(a-c_A^*)_+\quad\text{and}\quad U_B(b)=(b-c_B^*)_+\qquad\text{for all } a,b\in[0,L].$$
--
--   This is the uniqueness part of Theorem 1 ("the optimal mechanism offers only two options").
--
--   **Formalization Note** Stated on a general square $[0,L]^2$ (the baseline model has $L=1$; Section 7 uses $L = 1/\underline r$) so that it serves Theorem 1 and Corollaries 2 and 3 at once.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Theorem 1 (p. 14) and Lemmas 5-6 (pp. 24-26)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory

namespace ScreeningTollsDamages
namespace Gen

open Mechanism

theorem core_eq {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (hRA : AntiHazardShape (fun w o => (∫ t in (0 : ℝ)..w, g t o) / g w o) (Set.Ioo 0 L))
    (hRB : AntiHazardShape (fun w o => (∫ t in (0 : ℝ)..w, g o t) / g o w) (Set.Ioo 0 L))
    (sA sB cA cB : ℝ) (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (UA UB : ℝ → ℝ) (hUA0 : UA 0 = 0) (hUB0 : UB 0 = 0)
    (hUAc : ConvexOn ℝ (Set.Icc 0 L) UA) (hUBc : ConvexOn ℝ (Set.Icc 0 L) UB)
    (hUAm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UA x ≤ UA y ∧ UA y - UA x ≤ y - x)
    (hUBm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UB x ≤ UB y ∧ UB y - UB x ≤ y - x)
    (hA : densityMeasure L g {p | p ∈ typeSquare L ∧ UB p.2 < UA p.1} ≤ ENNReal.ofReal sA)
    (hB : densityMeasure L g {p | p ∈ typeSquare L ∧ UA p.1 < UB p.2} ≤ ENNReal.ofReal sB)
    (hP : densityMeasure L g {p | p ∈ typeSquare L ∧ 0 < max (UA p.1) (UB p.2)} ≤
      ENNReal.ofReal (sA + sB))
    (heq : ∫ p in typeSquare L, g p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) ≤
      ∫ p in typeSquare L, g p.1 p.2 * max (UA p.1) (UB p.2)) :
    (∀ a ∈ Set.Icc 0 L, UA a = max (a - cA) 0) ∧ (∀ b ∈ Set.Icc 0 L, UB b = max (b - cB) 0) := by sorry

end Gen
end ScreeningTollsDamages
