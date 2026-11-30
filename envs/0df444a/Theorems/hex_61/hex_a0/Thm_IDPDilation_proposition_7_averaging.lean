-- Prove2me | Theorems.hex_61.hex_a0.Thm_IDPDilation_proposition_7_averaging
-- name    : IDPDilation.proposition_7_averaging
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:52:36.723659+00:00
-- url     : https://prove2.me/theorems/61a0129e-408f-54ba-b893-921ab7734d74
-- title:
--   Proposition 7 of [Lig26], sufficiency core: averaging conformal pieces gives $h(z^*)\le\lambda h(z_A)+(1-\lambda)h(z_B)$ for attained values
-- statement:
--   Let $\mathcal A$ be a class of integer matrices that is closed under inverting columns and has the IDP after an $M$-dilation, $M\ge1$, and let $A\in\mathcal A\cap\mathbb Z^{m\times n}$. Let $r,z_A,z_B,b\in\mathbb Z^m$ and integers $0\le p\le k$, $k\ge1$, with
--
--   $$z_B-z_A=k\,b,$$
--
--   and let $x^A,x^B\in\mathbb Z^n$ satisfy $Ax^A=r+Mz_A$ and $Ax^B=r+Mz_B$. Then for every separable convex $f(x)=\sum_jf_j(x_j)$ with convex $f_j:\mathbb R\to\mathbb R$ there is $x^*\in\mathbb Z^n$ with
--
--   $$Ax^*=r+M\,(z_A+p\,b)\qquad\text{and}\qquad f(x^*)\le\Big(1-\frac pk\Big)f(x^A)+\frac pk\,f(x^B).$$
--
--   Note that $z_A+pb=\big(1-\frac pk\big)z_A+\frac pk z_B$. This is the core inequality (8)–(9) in the proof of the 'if' direction of Proposition 7 of [Lig26]. For value functions whose infima are attained, it gives $h(z^*)\le\lambda h(z_A)+(1-\lambda)h(z_B)$ for every lattice point $z^*=\lambda z_A+(1-\lambda)z_B$ on the segment.
--
--   **Formalization Note** The $f_j$ are real-valued and convex on $\mathbb R$. Vectors $Ax$ are written as `fun i => ∑ j, A i j * x j`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Section 2, pp. 7-8, proof of Proposition 7 (sufficiency), inequalities (8) and (9): 'Let y = x^B − x^A, which satisfies Ay = M(z^B − z^A) = kMb. Therefore, we can apply Observation 5 to obtain y^i ∈ Z^n, y^i ⊑ y, and Ay^i = Mb for i ∈ [k] so that y = y^1 + ··· + y^k. ... Convexity combined with y^i_j y_j ≥ 0 ... (8) ... summing (8) over all cardinality p subsets ... yields (9)', which gives a solution of A x = r + M z* with objective at most ((k−p)/k) f(x^A) + (p/k) f(x^B).

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem proposition_7_averaging (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hIDP : IDPAfterDilation cls M) (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (r zA zB b : Fin m → ℤ) (k p : ℕ) (hk : 0 < k) (hpk : p ≤ k)
    (hb : zB - zA = (k : ℤ) • b) (xA xB : Fin n → ℤ)
    (hxA : (fun i => ∑ j, A i j * xA j) = r + (M : ℤ) • zA)
    (hxB : (fun i => ∑ j, A i j * xB j) = r + (M : ℤ) • zB)
    (g : Fin n → ℝ → ℝ) (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) :
    ∃ x : Fin n → ℤ, (fun i => ∑ j, A i j * x j) = r + (M : ℤ) • (zA + (p : ℤ) • b) ∧
      ∑ j, g j (x j) ≤
        (1 - (p : ℝ) / k) * ∑ j, g j (xA j) + ((p : ℝ) / k) * ∑ j, g j (xB j) := by sorry

end IDPDilation
