-- Prove2me | Theorems.hex_c8.hex_15.Thm_DenseProdQSAT_Testing_homogeneous_common_root_param
-- name    : DenseProdQSAT.Testing.homogeneous_common_root_param
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:51:03.106588+00:00
-- url     : https://prove2.me/theorems/c81563d4-687a-4ddd-b27d-49be37bf8d9c
-- title:
--   Parametric homogeneous common-root criterion with polynomial degree bound
-- statement:
--   This is a parametric form of the homogeneous common-root criterion (Lemma 4.9 of the source), with a polynomial degree bound obtained by classical elimination with univariate resultants instead of Lazard's bound.
--
--   Let $d\ge0$. There is a function $D:\mathbb N\to\mathbb N$ with $D(N)\le (3(N+1))^{2^{d+1}}$ such that the following holds. Let $\kappa$ be a set of parameters and let $G_i\in\mathbb C[\kappa][v_1,\dots,v_d]$, $i\in I$ ($I$ finite), be polynomials in the variables $v$ whose coefficients are polynomials in the parameters. Assume each $G_i$ is homogeneous in $v$ of some degree $N_i\le N$, and every coefficient of every $G_i$ has total degree at most $e$ in the parameters. Then there are finitely many polynomials $Q_1,\dots,Q_s\in\mathbb C[\kappa]$ of total degree at most $D(N)\,e$ such that for every parameter value $p\in\mathbb C^{\kappa}$,
--
--   $$\exists\, v\in\mathbb C^d\setminus\{0\}:\ G_i(p;v)=0\ \ \forall i\in I\qquad\Longleftrightarrow\qquad Q_1(p)=\dots=Q_s(p)=0 .$$
--
--   In words, the set of parameters for which a homogeneous system has a nontrivial common zero is cut out by polynomials whose degree is polynomial in the degree bound $N$ (for fixed $d$) and linear in the parameter degree $e$. In the testing argument this criterion turns the existence of a compatible state $|v\rangle$ with a small approximate drop (Step 2 of the proof of Lemma 4.12) into the vanishing of finitely many polynomials in the amplitudes of the assigned qudits, so that the growth function of the approximate bad sets can be bounded by counting zero patterns.
--
--   **Formalization Note.** The $G_i$ are elements of `MvPolynomial (Fin d) (MvPolynomial κ ℂ)`; a parameter value $p$ is substituted coefficientwise by `MvPolynomial.map (MvPolynomial.eval p)`. For $d=0$ no nonzero $v$ exists and the family consists of a nonzero constant.
-- source:
--   Liu–Shao–Han–Zhang, Nearly Linear Sample Bounds for Testing Product-State Satisfiability of Dense Quantum k-SAT, STOC 2027 submission #35, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/35.pdf , Lemma 4.9 (p. 14) and its use in Step 2 of the proof of Lemma 4.12 (pp. 17-18); weaker-degree variant proved by Kronecker's elimination with univariate resultants (B. L. van der Waerden, Modern Algebra, Vol. II, Chapter XI, Elimination theory; D. Cox, J. Little, D. O'Shea, Ideals, Varieties, and Algorithms, Ch. 3 §§5-6 and Ch. 8 §5)

import Mathlib
set_option autoImplicit false

namespace DenseProdQSAT.Testing

theorem homogeneous_common_root_param (d : ℕ) :
    ∃ D : ℕ → ℕ, (∀ N, D N ≤ (3 * (N + 1)) ^ (2 ^ (d + 1))) ∧
      ∀ (κ ι : Type) [Fintype ι] (N e : ℕ)
        (G : ι → MvPolynomial (Fin d) (MvPolynomial κ ℂ)),
        (∀ i, ∃ n ≤ N, (G i).IsHomogeneous n) →
        (∀ i m, ((G i).coeff m).totalDegree ≤ e) →
        ∃ (s : ℕ) (Q : Fin s → MvPolynomial κ ℂ),
          (∀ b, (Q b).totalDegree ≤ D N * e) ∧
          ∀ p : κ → ℂ,
            ((∃ v : Fin d → ℂ, v ≠ 0 ∧
                ∀ i, MvPolynomial.eval v (MvPolynomial.map (MvPolynomial.eval p) (G i)) = 0) ↔
              ∀ b, MvPolynomial.eval p (Q b) = 0) := by sorry

end DenseProdQSAT.Testing
