-- Prove2me | Theorems.hex_c1.hex_ec.Thm_FourBlockIP_Thm2_framework_instance
-- name    : FourBlockIP.Thm2.framework_instance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:07.759719+00:00
-- url     : https://prove2.me/theorems/c1ece46e-2ff5-586f-9dbd-044a3dbdc971
-- title:
--   The Lemma 7 framework instance of a 4-block IP is correct (Koutecký–Lassota–Ligthart, proof of Theorem 2)
-- statement:
--   Let $I$ be a 4-block integer program with global variables $x_0\in\mathbb Z^p$, local variables $x_1,\dots,x_n\in\mathbb Z^t$, constraints
--   $$A_0x_0+\sum_{i=1}^nB_ix_i=b_0,\qquad C_ix_0+D_ix_i=b_i\ (i\in[n]),\qquad l\le x\le u,$$
--   entries of $B_i,D_i$ bounded by $\Delta$ in absolute value, and a separable convex objective $f$. Its framework instance, the instance of Lemma 7 used in the proof of Theorem 2, consists of the following data:
--   - the matrices
--   $$C=\begin{pmatrix}A_0\\C_1\\\vdots\\C_n\end{pmatrix},\qquad A=\begin{pmatrix}B_1&\cdots&B_n\\D_1&&\\&\ddots&\\&&D_n\end{pmatrix};$$
--   - the right-hand side $b=(b_0,b_1,\dots,b_n)$;
--   - the $n$-fold bounds $\hat l,\hat u$;
--   - the global bounds $l_0\le y\le u_0$, encoded as $Vy\le w$ with $\ell=2p$ inequalities;
--   - the objective split into a global part $g(y)=f(y,0)-f(0,0)$ and an $n$-fold part $\hat f(x)=f(0,x)$.
--
--   Then:
--
--   1. $g$ is convex; if $nt>0$, then $\hat f$ is separable convex; and $f(y,x)=g(y)+\hat f(x)$ for all real $y,x$.
--   2. Let $c=(l_0+u_0)/2$ and $\rho=\|u_0-l_0\|_\infty/2+1$. Then $\rho>0$, and every $y\in\mathbb R^p$ with $Vy\le w$ satisfies $\|y-c\|_\infty\le\rho$.
--   3. Every row of $A$ satisfies $\sum_j|A_{aj}|\le\Delta tn=:U$.
--   4. Every output that is correct for the framework problem
--   $$\min\{g(y)+\hat f(x): Cy+Ax=b,\ Vy\le w,\ \hat l\le x\le\hat u,\ y\in\mathbb Z^p,\ x\in\mathbb Z^{tn}\}$$
--   (either $[0]$ if infeasible, or $1$ followed by an optimal $(y,x)$) is a correct output for the 4-block IP: $[0]$ if and only if the 4-block IP is infeasible, and otherwise $1$ followed by the block encoding of an optimal solution.
--
--   These are the facts the proof of Theorem 2 uses to apply Lemma 7 to a 4-block IP: the side constraints define a bounded region of radius $\rho\le\|u-l\|_\infty$ (up to the additive constant), the $n$-fold matrix has $\|A\|_\infty\le\Delta tn$, and the framework's solution is a solution of the original problem.
--
--   **Formalization Note** The data are the definitions `fwA`, `fwC`, `fwb`, `fwl`, `fwu`, `fwV`, `fww`, `fwCenter`, `fwRho`, `fwG`, `fwF` of `Def_FourBlockIP_Thm2_FrameworkInstance`. Rows are indexed by $\mathrm{Fin}(r+ns)$ and the $n$-fold columns by $\mathrm{Fin}(nt)$, with column $it+j$ the $j$-th variable of block $i$. The radius carries an extra $+1$ so that it is positive. The separability of $\hat f$ is stated for $nt>0$: for $nt=0$ the platform's `SepConvex` forces the function on $\mathbb R^0$ to be $0$, while $\hat f$ is the constant $f(0)$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 9, proof of Theorem 2: 'We apply Lemma 7 with the constraint matrices C = [A_0; C_1; ...; C_n] and A = [B_1 ··· B_n; D_1, ..., D_n]. We encode the global variable bounds l_0 ≤ y ≤ u_0 in Vy ≤ w with ℓ = 2p constraints. We directly insert the right-hand side vector b, the n-fold variable bounds l̂, û, and the objective function (y,x) ↦ f(y,x) into Lemma 7. We can take ρ ≤ ‖u_0 − l_0‖∞ ≤ ‖u − l‖∞. ... ‖A‖∞ ≤ Δtn =: U.'

import Mathlib
import Definitions.hex_a7.hex_67.Def_FourBlockIP_FPT_Framework
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity
import Definitions.hex_b1.hex_98.Def_FourBlockIP_Thm2_FrameworkInstance

namespace FourBlockIP.Thm2

open FourBlockIP.FPT

theorem framework_instance (I : Instance) :
    (∀ f : (Var I → ℝ) → ℝ, SepConvex f →
      ConvexOn ℝ Set.univ (fwG I f) ∧ (0 < I.n * I.t → SepConvex (fwF I f)) ∧
      ∀ (y : Fin I.p → ℝ) (x : Fin (I.n * I.t) → ℝ),
        f (Sum.elim y (fun ij => x (finProdFinEquiv ij))) = fwG I f y + fwF I f x) ∧
    (0 < fwRho I ∧ ∀ y : Fin I.p → ℝ, (∀ i, (∑ j, fwV I i j * y j) ≤ fww I i) →
      ∀ j, |y j - fwCenter I j| ≤ fwRho I) ∧
    (∀ a, (∑ c, (fwA I a c).natAbs) ≤ I.delta * I.t * I.n) ∧
    (∀ f : (Var I → ℝ) → ℝ, SepConvex f → ∀ out : List ℤ,
      mixedCorrect (fwA I) (fwC I) (fwl I) (fwu I) (fwb I) (fwV I) (fww I)
        (fwG I f) (fwF I f) out → CorrectOutput I f out) := by sorry

end FourBlockIP.Thm2
