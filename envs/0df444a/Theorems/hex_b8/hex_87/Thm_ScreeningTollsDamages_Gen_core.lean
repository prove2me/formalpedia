-- Prove2me | Theorems.hex_b8.hex_87.Thm_ScreeningTollsDamages_Gen_core
-- name    : ScreeningTollsDamages.Gen.core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:57:01.937508+00:00
-- url     : https://prove2.me/theorems/b887e639-ea0c-5353-86fd-2a5db08b86fa
-- title:
--   Anti-hazard monotonicity makes market-clearing tolls welfare-optimal
-- statement:
--   Let $g$ (supply density) and $h$ (welfare density) be continuous and non-negative on $[0,L]^2$, with $g>0$ on $(0,L)^2$, and let $G$ be the measure with density $g$. Suppose the weighted inverse anti-hazard ratios
--   $$R_A(a,b)=\frac{\int_0^a h(t,b)\,dt}{g(a,b)},\qquad R_B(a,b)=\frac{\int_0^b h(a,t)\,dt}{g(a,b)}$$
--   are non-decreasing in both arguments on $(0,L)^2$. Let $(c_A^*,c_B^*)$ be market-clearing tolls for supplies $s_A,s_B$ under $G$. Let $U_A,U_B:[0,L]\to\mathbb R$ be convex, non-decreasing and $1$-Lipschitz with $U_A(0)=U_B(0)=0$, and suppose
--   $$G\{U_B(b)<U_A(a)\}\le s_A,\quad G\{U_A(a)<U_B(b)\}\le s_B,\quad G\{\max(U_A(a),U_B(b))>0\}\le s_A+s_B.$$
--   Then
--   $$\int_{[0,L]^2} h(a,b)\max\{U_A(a),U_B(b)\}\,da\,db\;\le\;\int_{[0,L]^2} h(a,b)\max\{(a-c_A^*)_+,(b-c_B^*)_+\}\,da\,db.$$
--
--   By the representation of incentive-compatible mechanisms through $(U_A,U_B)$, this says that under the (weighted) anti-hazard-rate condition of Theorem 1 and Corollary 2 no feasible mechanism yields more welfare than the market-clearing toll mechanism. With $h=g=f$ it is the welfare part of Theorem 1; with $h=\lambda g$ it is Corollary 2. Only the non-strict monotonicity is needed for this inequality.
--
--   **Formalization Note** This replaces the optimal-control route of Lemmas 4-6 by a direct comparison: one of the two indirect utilities is pointwise below its toll counterpart, and the other side is compared slice by slice using the monotone anti-hazard ratio. The quality rule is not restricted (Assumption 2 is not needed).
--
--   **Formalization Note** Stated on a general square $[0,L]^2$ (the baseline model has $L=1$; Section 7 uses $L = 1/\underline r$) so that it serves Theorem 1 and Corollaries 2 and 3 at once.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Theorem 1 (p. 14), Lemma 2 (p. 21), Lemma 6 and its proof (Appendix C.10, pp. 53-55), Corollary 2 (p. 28)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory

namespace ScreeningTollsDamages
namespace Gen

open Mechanism

theorem core {L : ℝ} (hL : 0 < L) (g h : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (hhc : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (typeSquare L))
    (hh0 : ∀ p ∈ typeSquare L, 0 ≤ h p.1 p.2)
    (hRA : (∀ o ∈ Set.Ioo 0 L, MonotoneOn (fun w => (∫ t in (0 : ℝ)..w, h t o) / g w o) (Set.Ioo 0 L)) ∧
      (∀ w ∈ Set.Ioo 0 L, MonotoneOn (fun o => (∫ t in (0 : ℝ)..w, h t o) / g w o) (Set.Ioo 0 L)))
    (hRB : (∀ o ∈ Set.Ioo 0 L, MonotoneOn (fun w => (∫ t in (0 : ℝ)..w, h o t) / g o w) (Set.Ioo 0 L)) ∧
      (∀ w ∈ Set.Ioo 0 L, MonotoneOn (fun o => (∫ t in (0 : ℝ)..w, h o t) / g o w) (Set.Ioo 0 L)))
    (sA sB cA cB : ℝ) (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (UA UB : ℝ → ℝ) (hUA0 : UA 0 = 0) (hUB0 : UB 0 = 0)
    (hUAc : ConvexOn ℝ (Set.Icc 0 L) UA) (hUBc : ConvexOn ℝ (Set.Icc 0 L) UB)
    (hUAm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UA x ≤ UA y ∧ UA y - UA x ≤ y - x)
    (hUBm : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, x ≤ y → UB x ≤ UB y ∧ UB y - UB x ≤ y - x)
    (hA : densityMeasure L g {p | p ∈ typeSquare L ∧ UB p.2 < UA p.1} ≤ ENNReal.ofReal sA)
    (hB : densityMeasure L g {p | p ∈ typeSquare L ∧ UA p.1 < UB p.2} ≤ ENNReal.ofReal sB)
    (hP : densityMeasure L g {p | p ∈ typeSquare L ∧ 0 < max (UA p.1) (UB p.2)} ≤
      ENNReal.ofReal (sA + sB)) :
    ∫ p in typeSquare L, h p.1 p.2 * max (UA p.1) (UB p.2) ≤
      ∫ p in typeSquare L, h p.1 p.2 * max (max (p.1 - cA) 0) (max (p.2 - cB) 0) := by sorry

end Gen
end ScreeningTollsDamages
