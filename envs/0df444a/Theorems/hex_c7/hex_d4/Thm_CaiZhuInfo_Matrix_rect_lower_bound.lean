-- Prove2me | Theorems.hex_c7.hex_d4.Thm_CaiZhuInfo_Matrix_rect_lower_bound
-- name    : CaiZhuInfo.Matrix.rect_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:04:08.705607+00:00
-- url     : https://prove2.me/theorems/c7d4db0e-e51a-43ff-863e-390106410c61
-- title:
--   Per-public-tape information lower bound for matrix multiplication
-- statement:
--   Let $F$ be a finite field with $q=|F|$, $L_q=\log_2q$, let $m\ge1$, $1\le t\le s$, and let $U$ be the product-uniform law on $\mathcal X\times\mathcal Y=F^{t\times m}\times F^{s\times m}$. Let $\mathcal H$ be a finite set and let $a(h,x)\ge0$, $b(h,z,y)\ge0$ ($h\in\mathcal H$, $x\in\mathcal X$, $y\in\mathcal Y$, $z\in F^{t\times s}$) satisfy
--   $$\sum_{h}\sum_{z}a(h,x)\,b(h,z,y)=1\qquad\text{for all }x,y .$$
--   These data describe a protocol at a fixed public tape: $\Pr[H=h,\hat Z=z\mid x,y]=a(h,x)b(h,z,y)$. Put $K(x,y,h)=a(h,x)\sum_zb(h,z,y)$ and let
--   $$\eta=\sum_{x,y}U(x,y)\sum_h\sum_{z\ne xy^\top}a(h,x)\,b(h,z,y)$$
--   be the average error of Bob's output. Then, with $\mathrm{fc}_U(K)=I(H;X\mid Y)+I(H;Y\mid X)$ the finite information cost,
--
--   1. $\mathrm{fc}_U(K)\ge0$;
--   2. $$\mathrm{fc}_U(K)\ \ge\ mtL_q\Big(1-\frac{q^{ts}}{q^{ts}-1}\eta\Big)-c_0\,\kappa_{q,t,s};$$
--   3. if $\eta=0$ then $\mathrm{fc}_U(K)\ge mtL_q$.
--
--   Here $c_0=\log_2(16+8\sqrt2)$ and $\kappa_{q,t,s}=\mathbb E_{\Lambda\ne0}\,t/\operatorname{rank}\Lambda$. This is the lower bound of Theorem 1.2 for a protocol whose public randomness has been fixed: by posterior product structure the cost equals the average over transcripts of $D(P_{X|h}\|U)+D(P_{Y|h}\|U)$, Bob's randomized output can be replaced by a deterministic decoder at each transcript, and the matrix prediction bound is applied transcript by transcript.
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, proof of Theorem 1.2, §6.3 pp.21–23 (eqs. (37)–(42)), using Lemma 6.1 and Lemma E.1 (App. E.1)

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel

open MeasureTheory
open scoped Classical ENNReal

namespace CaiZhuInfo.Matrix

theorem rect_lower_bound {F : Type} [Field F] [Fintype F]
    (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s) {H : Type} [Fintype H]
    (a : H → Mat F t m → ℝ) (b : H → Mat F t s → Mat F s m → ℝ)
    (ha : ∀ h x, 0 ≤ a h x) (hb : ∀ h z y, 0 ≤ b h z y)
    (hsum : ∀ x y, ∑ h, ∑ z, a h x * b h z y = 1) :
    let K : Mat F t m → Mat F s m → H → ℝ := fun x y h => a h x * ∑ z, b h z y
    let err : ℝ := ∑ x, ∑ y, mass (matrixPrior F t s m) (x, y) *
      ∑ h, ∑ z, (if z = matrixProduct x y then 0 else a h x * b h z y)
    let Q : ℝ := (Fintype.card F : ℝ) ^ (t * s)
    0 ≤ finiteCost (matrixPrior F t s m) K ∧
    (m : ℝ) * t * logTwo (Fintype.card F) * (1 - Q / (Q - 1) * err) - c₀ * kappa F t s ≤
      finiteCost (matrixPrior F t s m) K ∧
    (err = 0 → (m : ℝ) * t * logTwo (Fintype.card F) ≤ finiteCost (matrixPrior F t s m) K) := by sorry

end CaiZhuInfo.Matrix
