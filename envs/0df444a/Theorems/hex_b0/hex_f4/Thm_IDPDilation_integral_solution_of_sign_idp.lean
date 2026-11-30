-- Prove2me | Theorems.hex_b0.hex_f4.Thm_IDPDilation_integral_solution_of_sign_idp
-- name    : IDPDilation.integral_solution_of_sign_idp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:39.892648+00:00
-- url     : https://prove2.me/theorems/b0f4811c-e2a5-55c2-baee-5cd30bcd6557
-- title:
--   Sign inversion: if all column sign-flips of $A$ have the IDP after an $N$-dilation, $Au=Mc$ has an integral solution
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ and $N\ge1$. Suppose every matrix $A^\sigma$ obtained from $A$ by inverting the signs of a set of columns has the IDP after an $N$-dilation: for every sign pattern $\sigma$ and every $b\in\mathbb Z^m$ the polyhedron $N\cdot\{x\in\mathbb R^n_{\ge0}:A^\sigma x=b\}$ has the integer decomposition property. Let $M$ be a multiple of $N$ and $c\in\mathbb Z^m$. If
--
--   $$Au=M\,c$$
--
--   for some real vector $u\in\mathbb R^n$ (of arbitrary signs), then there is an integer vector $x\in\mathbb Z^n$ with $Ax=M\,c$.
--
--   This is the argument in the proof of Lemma 17 of Ligthart that the system $Ax^*=r$ has an integral solution. The vector $M[\tilde z_1;0]$ lies in the column space of $A$. 'We can invert the sign of some columns of $A$ to obtain a matrix $A'$ and nonnegative $y'\in\mathbb R^n_{\ge0}$ such that $A'y'=M[\tilde z_1;0]$. By assumption, $A'$ has the IDP after an $N$ dilation and $M$ is a multiple of $N$ … there exists an integral $\tilde y'\in\mathbb Z^n_{\ge0}$ such that $A'\tilde y'=M[\tilde z_1;0]$. Reverting the sign inversion shows that there is an integral $\tilde y\in\mathbb Z^n$ so that $A\tilde y=M[\tilde z_1;0]$.' The hypothesis on all sign patterns expresses that the matrix class is closed under inverting columns.
--
--   **Formalization Note** A sign pattern is a Boolean vector $\sigma$; column $j$ of $A^\sigma$ is $-A_{\cdot j}$ if $\sigma_j$ holds and $A_{\cdot j}$ otherwise. The IDP is the platform predicate `HasIDP`.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 17, p. 18: 'We can invert the sign of some columns of A to obtain a matrix A' and nonnegative y' such that A'y' = M[z;0]. By assumption, A' has the IDP after an N dilation and M is a multiple of N. ... there exists an integral y' ... Reverting the sign inversion shows that there is an integral y in Z^n so that Ay = M[z;0].'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem integral_solution_of_sign_idp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (N M : ℕ)
    (hN : 0 < N) (hNM : N ∣ M)
    (hA : ∀ σ : Fin n → Bool, ∀ b : Fin m → ℤ, HasIDP ((N : ℝ) • {x : Fin n → ℝ |
      (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (((if σ j then -A i j else A i j : ℤ)) : ℝ) * x j) = castVec b}))
    (c : Fin m → ℤ) (u : Fin n → ℝ) (hu : ∀ i, ∑ j, (A i j : ℝ) * u j = (M : ℝ) * c i) :
    ∃ x : Fin n → ℤ, ∀ i, ∑ j, A i j * x j = (M : ℤ) * c i := by
  sorry

end IDPDilation
