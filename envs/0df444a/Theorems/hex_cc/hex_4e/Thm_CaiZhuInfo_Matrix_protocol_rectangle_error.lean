-- Prove2me | Theorems.hex_cc.hex_4e.Thm_CaiZhuInfo_Matrix_protocol_rectangle_error
-- name    : CaiZhuInfo.Matrix.protocol_rectangle_error
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:03:38.83909+00:00
-- url     : https://prove2.me/theorems/cc4eb58d-2360-54ba-ae86-76840cd37ba4
-- title:
--   Rectangle factorization of protocol outcomes and Bob's output
-- statement:
--   Let $\Pi$ be a finite interactive protocol with public tape $R\sim\nu$, finite input sets $\mathcal X,\mathcal Y$ with discrete $\sigma$-algebras, a finite output set $\mathcal Z$, an input law $\mu$ and a target function $f:\mathcal X\times\mathcal Y\to\mathcal Z$. Then there are nonnegative functions $a_r(h,x)$ and $b_r(h,z,y)$, indexed by the public tape value $r$, terminal histories $h$, inputs and outputs, such that for every $r,x,y,h$:
--
--   1. (rectangle property of protocol trees) the outcome kernel factors as
--   $$\Pr[H=h\mid X=x,Y=y,R=r]=a_r(h,x)\sum_{z\in\mathcal Z}b_r(h,z,y),$$
--   where $\Pr[H=h,\ \text{Bob outputs }z\mid x,y,r]=a_r(h,x)\,b_r(h,z,y)$;
--   2. $\sum_h\sum_z a_r(h,x)\,b_r(h,z,y)=1$;
--   3. the average error of $\Pi$ under $\mu$ is
--   $$\Pr[\hat f(X,Y)\ne f(X,Y)]=\int\sum_{x,y}\mu(x,y)\sum_h\sum_{z\ne f(x,y)}a_r(h,x)\,b_r(h,z,y)\,d\nu(r),$$
--   and the integrand is $\nu$-integrable.
--
--   Here $a_r(h,x)$ is the probability over Alice's private tape that Alice's messages agree with $h$, and $b_r(h,z,y)$ is the probability over Bob's private tape that Bob's messages agree with $h$ and his final output is $z$. This is the standard factorization of protocol likelihoods used for posterior product structure and local decoding.
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, Appendix E.1, proofs of Lemma E.1 and Lemma 6.1 (pp. 33–34): factorization of protocol-tree likelihoods

import Mathlib
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem protocol_rectangle_error {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) (f : X → Y → Z) :
    ∃ (a : P.shared.Carrier → P.tree.Outcome → X → ℝ)
      (b : P.shared.Carrier → P.tree.Outcome → Z → Y → ℝ),
      (∀ r h x, 0 ≤ a r h x) ∧ (∀ r h z y, 0 ≤ b r h z y) ∧
      (∀ r x y, ∑ h, ∑ z, a r h x * b r h z y = 1) ∧
      (∀ r x y h, P.outcomeKernel r x y h = a r h x * ∑ z, b r h z y) ∧
      Integrable (fun r => ∑ x, ∑ y, mass μ (x, y) *
        ∑ h, ∑ z, (if z = f x y then 0 else a r h x * b r h z y)) P.shared.law ∧
      P.averageError μ f = ∫ r, ∑ x, ∑ y, mass μ (x, y) *
        ∑ h, ∑ z, (if z = f x y then 0 else a r h x * b r h z y) ∂P.shared.law := by sorry

end CaiZhuInfo.Matrix
