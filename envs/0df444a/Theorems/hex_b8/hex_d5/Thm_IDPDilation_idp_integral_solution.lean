-- Prove2me | Theorems.hex_b8.hex_d5.Thm_IDPDilation_idp_integral_solution
-- name    : IDPDilation.idp_integral_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:52.089606+00:00
-- url     : https://prove2.me/theorems/b8d529b4-73e7-5ce3-8255-69881d905f1c
-- title:
--   IDP after an $N$-dilation: a feasible system $Ay=Mc,\ y\ge0$ with $N\mid M$ has an integral solution
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have the IDP after an $N$-dilation ($N\ge1$), i.e. $N\cdot\{x\in\mathbb R^n_{\ge0}:Ax=b\}$ has the integer decomposition property for every $b\in\mathbb Z^m$. Let $M$ be a multiple of $N$ and $c\in\mathbb Z^m$. If the system
--
--   $$Ay=M\,c,\qquad y\in\mathbb R^n_{\ge0}$$
--
--   has a real solution, then it has an integral solution $\tilde y\in\mathbb Z^n_{\ge0}$ with $A\tilde y=M\,c$.
--
--   This is the step in the proof of Lemma 17 of Ligthart: '$A'$ has the IDP after an $N$ dilation and $M$ is a multiple of $N$. Thus, the polyhedron $\{y'\in\mathbb R^n_{\ge0}:A'y'=N\cdot(\tfrac MN\cdot[\tilde z_1;0])\}$ has the IDP. Since integrality of a polyhedron is a necessary condition for it to have the IDP, there exists an integral $\tilde y'\in\mathbb Z^n_{\ge0}$ such that $A'\tilde y'=M[\tilde z_1;0]$.'
--
--   **Formalization Note** The IDP is the platform predicate `HasIDP`; the polyhedra are subsets of $\mathbb R^n$ with the integer matrix cast to the reals.
-- source:
--   K. Ligthart, Integer decomposition property and dilations (cited as [Lig26] in Koutecký–Lassota–Ligthart, 4-Block IP is in FPT), proof of Lemma 17, p. 18: 'By assumption, A' has the IDP after an N dilation and M is a multiple of N. Thus, the polyhedron {y' : A'y' = N·(M/N·[z;0])} has the IDP. Since integrality of a polyhedron is a necessary condition for it to have the IDP, there exists an integral y in Z^n_{>=0} such that A'y = M[z;0].'

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

open scoped Pointwise

namespace IDPDilation

open FourBlockIP.FPT

theorem idp_integral_solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (N M : ℕ) (hN : 0 < N)
    (hNM : N ∣ M)
    (hA : ∀ b : Fin m → ℤ, HasIDP ((N : ℝ) • {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
      (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}))
    (c : Fin m → ℤ) (y : Fin n → ℝ) (hy0 : ∀ j, 0 ≤ y j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = (M : ℝ) * c i) :
    ∃ y' : Fin n → ℤ, (∀ j, 0 ≤ y' j) ∧ ∀ i, ∑ j, A i j * y' j = (M : ℤ) * c i := by
  sorry

end IDPDilation
