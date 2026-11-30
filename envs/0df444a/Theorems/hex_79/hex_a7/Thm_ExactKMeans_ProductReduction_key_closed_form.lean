-- Prove2me | Theorems.hex_79.hex_a7.Thm_ExactKMeans_ProductReduction_key_closed_form
-- name    : ExactKMeans.ProductReduction.key_closed_form
-- status  : Proved
-- author  : @milia
-- created : 2026-11-29T10:34:57.362363+00:00
-- url     : https://prove2.me/theorems/79a7f19a-7927-555d-9229-7c219da1610e
-- title:
--   Closed form of the key positions (Lemma 17)
-- statement:
--   Use the Section 5 normalization: $a,b\ge1$, $ab\ge2$, odd $t\ge3$, $N=abt$, $\delta=N^{-5}$, the angle $\alpha$ and radius $r$ of the construction, $\beta=\arcsin\frac1{4a^2\sqrt b}$ and $\theta_i=\arcsin\frac{i+1}{a^2}$. In $\mathbb R^{2b+1}$ with standard frame $e_j,e_j^\perp$ ($j<b$) and axis $\hat e$, selector $i$ has origin $O_i=4(i+1)\hat e$, local frame vectors $E_{ij},E^\perp_{ij}$ and mean direction $\bar E^\perp_i$ (Definition 4). For a state $s$ write $\varphi(s)=2\big(s-\tfrac{t-1}2\big)\alpha$ and $\rho_i(j,s)=-\sin\varphi(s)\,E_{ij}+\cos\varphi(s)\,E^\perp_{ij}$.
--
--   A candidate is a pair of vertices $(i',j',s')$, $(i'',j'',s'')$ with $(i',j')$ of smaller color rank than $(i'',j'')$; then $i'\le i''$. Put $\Delta=i''-i'$.
--
--   This lemma writes the key positions out explicitly, in terms of the defining coefficients only. Fix a candidate and a sign $\sigma=\pm1$, and expand the key as
--   $$
--   x=\sum_{j<b}\big(\xi_je_j+\eta_je_j^\perp\big)+\zeta\,\hat e .
--   $$
--   Write $s_k,c_k$ for $\sin\theta,\cos\theta$ of $i'$ ($k=1$) and $i''$ ($k=2$), $c_{\varphi k},s_{\varphi k}$ for $\cos\varphi,\sin\varphi$ of $s'$ and $s''$, $s_b=\sqrt b$, $s_\beta,c_\beta$ for $\sin\beta,\cos\beta$, $e=[j'=j'']$, $T=4\Delta$, $\sin\psi=s_2c_1-c_2s_1$ and $\cos\psi=c_2c_1+s_2s_1$.
--
--   **Claim.** There are scalars $A_\xi,B_\xi,C_\xi,A_\eta,B_\eta,C_\eta,Z_\zeta$, given below, such that for every $j<b$
--   $$
--   \xi_j=A_\xi+B_\xi[j=j']+C_\xi[j=j''],\qquad \eta_j=A_\eta+B_\eta[j=j']+C_\eta[j=j''],\qquad \zeta=Z_\zeta .
--   $$
--
--   1. **Same selector** ($i'=i''$). With $g_1=\sigma\delta$, $g_2=t\delta$ and $h=g_1c_{\varphi1}-g_2c_{\varphi2}$:
--   $$
--   A_\xi=h\,\frac{(1+s_\beta)s_1}{b},\quad B_\xi=-g_1(s_{\varphi1}c_1+c_{\varphi1}s_1),\quad C_\xi=g_2(s_{\varphi2}c_1+c_{\varphi2}s_1),
--   $$
--   $$
--   A_\eta=\frac{g_1\big(2s_{\varphi1}s_1+c_{\varphi1}(s_\beta-1)c_1\big)-g_2\big(2s_{\varphi2}s_1+c_{\varphi2}(s_\beta-1)c_1\big)}{b},
--   $$
--   $$
--   B_\eta=g_1(c_{\varphi1}c_1-s_{\varphi1}s_1),\quad C_\eta=-g_2(c_{\varphi2}c_1-s_{\varphi2}s_1),\quad Z_\zeta=4(i'+1)+\frac{h\,c_\beta}{s_b}.
--   $$
--   2. **Distinct selectors** ($i'<i''$). For $(X,Y,Z)\in\mathbb R^3$ put $q_1=s_\beta(s_1X+c_1Y)+c_\beta Z$, $q_2=s_\beta(s_2X+c_2Y)+c_\beta Z-c_\beta T$, $m_k=c_kX-s_kY$,
--   $$
--   U_1=\frac{\cos\psi\,q_1\frac{b-1}{s_b}-q_2\frac{be-1}{s_b}}{\sin\psi}+\frac{m_1}{s_b},\qquad
--   U_2=\frac{q_1\frac{be-1}{s_b}-\cos\psi\,q_2\frac{b-1}{s_b}}{\sin\psi}+\frac{m_2}{s_b},
--   $$
--   and define the affine residuals
--   $$
--   R_1=c_{\varphi1}s_bq_1-s_{\varphi1}U_1,\qquad R_2=c_{\varphi2}s_bq_2-s_{\varphi2}U_2+t\delta+s_bc_\beta T,
--   $$
--   $$
--   R_4=4\Delta\Big(Z-\frac T2\Big)+r\Big(m_1+m_2+\frac{(c_{\varphi1}-1)U_1+s_{\varphi1}s_bq_1+(c_{\varphi2}-1)U_2+s_{\varphi2}s_bq_2}{s_b}\Big).
--   $$
--   Let $M$ be the $3\times3$ matrix with columns $R(e_k)-R(0)$ and let $(X,Y,Z)$ be given by Cramer's rule for $M(X,Y,Z)^{\mathsf T}=(\sigma\delta-R_1(0),-R_2(0),-R_4(0))^{\mathsf T}$. With $q_k$ evaluated there, $a_k=-q_k/s_b$, $b_k=b\,q_k/s_b$, $P=\frac{\cos\psi\,a_1-a_2}{\sin\psi}$, $Q=\frac{\cos\psi\,b_1}{\sin\psi}$, $R=\frac{b_2}{\sin\psi}$:
--   $$
--   A_\xi=c_1P-s_1a_1+\frac X{s_b},\quad B_\xi=c_1Q-s_1b_1,\quad C_\xi=-c_1R,
--   $$
--   $$
--   A_\eta=s_1P+c_1a_1+\frac Y{s_b},\quad B_\eta=s_1Q+c_1b_1,\quad C_\eta=-s_1R,\quad Z_\zeta=Z+4(i'+1).
--   $$
--
--   The lemma turns the uniquely defined key into a finite arithmetic recipe over the coefficients supplied as input, which is what the computability part of Lemma 17 needs.
--
--   **Formalization Note.** The coordinates are the entries $x_{2j}$, $x_{2j+1}$, $x_{2b}$ of the point. The scalars are written with local `let` bindings, and Cramer's rule is spelled out as $3\times3$ determinants.
-- source:
--   Bai, Fomin, Xu (2026), Exact Euclidean k-Means: Faster in the Plane, Hard Beyond It, held STOC 2027 submission; SHA-256 89f18334320ba73627305c6f8870ae70fef423ca012f8b71a3052e407c7e62ec, Lemma 17, printed p. 38 (PDF 39): the explicit/unique key pair, written out

import Definitions.hex_27.hex_eb.Def_ExactKMeans_ProductReduction_Placement

open scoped BigOperators Classical
open Finset
open ExactKMeans.ProductReduction

namespace ExactKMeans.ProductReduction

/-- Closed form of the key: its coordinates are affine in the indicators `[j = j′]`, `[j = j″]`, with
scalars given by explicit formulas (a 3×3 Cramer solve in the distinct-selector case). -/
theorem key_closed_form (p : Parameters) (v : Candidate p) (sg : Bool) (j : Fin p.b) :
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
    let σ := sign sg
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
    let h0 := σ * δ - res1 0 0 0
    let h1 := 0 - res2 0 0 0
    let h2 := 0 - res4 0 0 0
    let DET := det3 m00 m01 m02 m10 m11 m12 m20 m21 m22
    let X := det3 h0 h1 h2 m10 m11 m12 m20 m21 m22 / DET
    let Y := det3 m00 m01 m02 h0 h1 h2 m20 m21 m22 / DET
    let Z := det3 m00 m01 m02 m10 m11 m12 h0 h1 h2 / DET
    let a1 := 0 - q1 X Y Z / sb
    let b1 := B * (q1 X Y Z / sb)
    let a2 := 0 - q2 X Y Z / sb
    let b2 := B * (q2 X Y Z / sb)
    let P := (cps * a1 - a2) / sps
    let Q := cps * b1 / sps
    let Rr := b2 / sps
    let g1 := σ * δ
    let g2 := (p.t : ℝ) * δ
    let hh := g1 * cf1 - g2 * cf2
    let w := (sβ - 1) * c1
    let k1 := 2 * s1
    let same := v.1.1.1.1 = v.1.2.1.1
    let axi := if same then hh * ((1 + sβ) * s1 / B) else c1 * P - s1 * a1 + X / sb
    let bxi := if same then 0 - g1 * (sf1 * c1 + cf1 * s1) else c1 * Q - s1 * b1
    let cxi := if same then g2 * (sf2 * c1 + cf2 * s1) else 0 - c1 * Rr
    let aeta := if same then (g1 * (sf1 * k1 + cf1 * w) - g2 * (sf2 * k1 + cf2 * w)) / B
      else s1 * P + c1 * a1 + Y / sb
    let beta := if same then g1 * (cf1 * c1 - sf1 * s1) else s1 * Q + c1 * b1
    let ceta := if same then 0 - g2 * (cf2 * c1 - sf2 * s1) else 0 - s1 * Rr
    let zeta := if same then 4 * ((v.1.1.1.1.val : ℝ) + 1) + hh * cβ / sb else Z + 4 * ((v.1.1.1.1.val : ℝ) + 1)
    let ind1 : ℝ := if j = v.1.1.1.2 then 1 else 0
    let ind2 : ℝ := if j = v.1.2.1.2 then 1 else 0
    key p v sg ⟨2 * j.val, by have := j.isLt; unfold Parameters.d; omega⟩ = axi + bxi * ind1 + cxi * ind2 ∧
    key p v sg ⟨2 * j.val + 1, by have := j.isLt; unfold Parameters.d; omega⟩ =
      aeta + beta * ind1 + ceta * ind2 ∧
    key p v sg ⟨2 * p.b, by unfold Parameters.d; omega⟩ = zeta := by
  sorry

end ExactKMeans.ProductReduction
