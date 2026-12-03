-- Prove2me | Theorems.hex_7b.hex_b3.Thm_ExactKMeans_ProductReduction_key_det_lower
-- name    : ExactKMeans.ProductReduction.key_det_lower
-- status  : Proved
-- author  : @milia
-- created : 2026-12-02T16:53:05.253558+00:00
-- url     : https://prove2.me/theorems/7bb384f3-2792-58e5-9d28-1ab0b92bc719
-- title:
--   The key system of the Lemma 23 construction is well conditioned
-- statement:
--   Under the Section 5 normalization ($a,b\ge1$, $ab\ge2$, every color class of the same odd size $t\ge3$, $N=abt$, $d=2b+1$), let $v$ be a candidate pair whose two vertices lie in different selectors $i_1<i_2$. In the closed form of the key positions (`key_closed_form`), the three remaining unknowns $(X,Y,Z)$ solve a $3\times3$ linear system $M\,(X,Y,Z)^{\mathsf T}=h$ by Cramer's rule. Here the entries of $M$ are the coefficients of the affine residual functions $\mathrm{res}_1,\mathrm{res}_2,\mathrm{res}_4$. The determinant $\mathrm{DET}=\det M$ satisfies
--   $$|\mathrm{DET}|\ \ge\ \frac{1}{16\,a^6}.$$
--
--   At $\alpha=0$ the determinant equals $-4D\,b\,\sin^2\beta\,\sin(\theta_{i_2}-\theta_{i_1})$, where $D=i_2-i_1$. Since $\sin^2\beta=1/(16a^4b)$ and $\sin(\theta_{i_2}-\theta_{i_1})\ge 2/(\pi a^2)$, this is at least $1/(8a^6)$. The true determinant differs from it by a relative error of order $t\alpha$; numerically the relative error is about $10^{-7}$ already for $N\le18$.
--
--   The bound is used to control the error of the key positions when they are computed from approximate coefficients (computation part of Lemma 24).
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 24, printed p. 56 (PDF 57): conditioning of the key system (Definition 5) needed to compute the integer instance from approximate coefficients

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace ExactKMeans.ProductReduction

/-- Lower bound for the determinant of the 3×3 Cramer system in the closed form of the key
(distinct selectors): `|DET| ≥ 1/(16a⁶)`. -/
theorem key_det_lower (p : Parameters) (v : Candidate p) (hlt : v.1.1.1.1 < v.1.2.1.1) :
    let δ := p.delta
    let sb := Real.sqrt p.b
    let sβ := Real.sin p.beta
    let cβ := Real.cos p.beta
    let s1 := Real.sin (p.theta v.1.1.1.1)
    let c1 := Real.cos (p.theta v.1.1.1.1)
    let s2 := Real.sin (p.theta v.1.2.1.1)
    let c2 := Real.cos (p.theta v.1.2.1.1)
    let cf1 := Real.cos (2 * stateValue p v.1.1.2 * p.alpha)
    let sf1 := Real.sin (2 * stateValue p v.1.1.2 * p.alpha)
    let cf2 := Real.cos (2 * stateValue p v.1.2.2 * p.alpha)
    let sf2 := Real.sin (2 * stateValue p v.1.2.2 * p.alpha)
    let B : ℝ := p.b
    let e : ℝ := if v.1.1.1.2 = v.1.2.1.2 then 1 else 0
    let D : ℝ := (v.1.2.1.1.val : ℝ) - v.1.1.1.1.val
    let T := 4 * D
    let sps := s2 * c1 - c2 * s1
    let cps := c2 * c1 + s2 * s1
    let q1 := fun X Y Z : ℝ => sβ * (s1 * X + c1 * Y) + cβ * Z
    let q2 := fun X Y Z : ℝ => sβ * (s2 * X + c2 * Y) + cβ * Z - cβ * T
    let m1 := fun X Y : ℝ => c1 * X - s1 * Y
    let m2 := fun X Y : ℝ => c2 * X - s2 * Y
    let U1 := fun X Y Z : ℝ =>
      (cps * (q1 X Y Z * (B - 1) / sb) - q2 X Y Z * (B * e - 1) / sb) / sps + m1 X Y / sb
    let U2 := fun X Y Z : ℝ =>
      (q1 X Y Z * (B * e - 1) / sb - cps * (q2 X Y Z * (B - 1) / sb)) / sps + m2 X Y / sb
    let res1 := fun X Y Z : ℝ => cf1 * sb * q1 X Y Z - sf1 * U1 X Y Z
    let res2 := fun X Y Z : ℝ => cf2 * sb * q2 X Y Z - sf2 * U2 X Y Z + (p.t : ℝ) * δ + sb * cβ * T
    let res4 := fun X Y Z : ℝ => 4 * D * (Z - T / 2) + p.r * ((m1 X Y + m2 X Y) +
      ((cf1 - 1) * U1 X Y Z + sf1 * sb * q1 X Y Z + (cf2 - 1) * U2 X Y Z + sf2 * sb * q2 X Y Z) / sb)
    let det3 := fun a b c d e f g h i : ℝ => a * (e * i - f * h) - d * (b * i - c * h) + g * (b * f - c * e)
    let m00 := res1 1 0 0 - res1 0 0 0
    let m01 := res2 1 0 0 - res2 0 0 0
    let m02 := res4 1 0 0 - res4 0 0 0
    let m10 := res1 0 1 0 - res1 0 0 0
    let m11 := res2 0 1 0 - res2 0 0 0
    let m12 := res4 0 1 0 - res4 0 0 0
    let m20 := res1 0 0 1 - res1 0 0 0
    let m21 := res2 0 0 1 - res2 0 0 0
    let m22 := res4 0 0 1 - res4 0 0 0
    let DET := det3 m00 m01 m02 m10 m11 m12 m20 m21 m22
    1 / (16 * (p.a : ℝ) ^ 6) ≤ |DET| := by
  sorry

end ExactKMeans.ProductReduction
