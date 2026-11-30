-- Prove2me | Theorems.hex_bc.hex_65.Thm_IDPDilation_pairwise_average
-- name    : IDPDilation.pairwise_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:32.646222+00:00
-- url     : https://prove2.me/theorems/bc6554fc-7d42-5c6b-b0cd-804e3652454c
-- title:
--   Pairwise averaging of solutions on a dilated grid (Ligthart, Lemma 6)
-- statement:
--   Let $\mathcal A$ be a class of integer constraint matrices that is closed under inverting columns and has the IDP after an $M$-dilation, $M\ge1$. Let $A\in\mathcal A$ be $m\times n$, and let $r,z\in\mathbb Z^m$. Suppose $x_A,x_B\in\mathbb Z^n$ are solutions on two grid points placed symmetrically around $r$:
--
--   $$Ax_A=r-Mz,\qquad Ax_B=r+Mz.$$
--
--   Then there are $\hat x_A,\hat x_B\in\mathbb Z^n$ with the following properties.
--
--   1. Both are solutions at the midpoint: $$A\hat x_A=A\hat x_B=r.$$
--   2. They have the same sum: $\hat x_A+\hat x_B=x_A+x_B$.
--   3. Each coordinate of $\hat x_A$ and of $\hat x_B$ lies between the corresponding coordinates of $x_A$ and $x_B$.
--
--   This is the pairwise solution-modification step behind midpoint convexity of the value function $h(z)=\min\{f(x): Ax=r+Mz\}$ for separable convex $f$. For such $f$, properties 2 and 3 imply $f(\hat x_A)+f(\hat x_B)\le f(x_A)+f(x_B)$, hence $2h(0)\le h(-z)+h(z)$.
--
--   **Formalization Note** The refinement relation $[\hat x_A,\hat x_B]\prec_r[x_A,x_B]$ of the source is represented by properties 2 and 3.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 7, Lemma 6 (the refinement [x̂A, x̂B] ≺r [xA, xB] is formalized as: same sum, and each coordinate of the new solutions lies between the corresponding coordinates of xA and xB). Uses the platform definitions IDPAfterDilation and ClosedUnderInvertingColumns.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem pairwise_average (cls : MatrixClass) (M : ℕ) (hM : 0 < M) (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r z : Fin m → ℤ) (xA xB : Fin n → ℤ)
    (hxA : (fun i => ∑ j, A i j * xA j) = r + (M : ℤ) • (-z))
    (hxB : (fun i => ∑ j, A i j * xB j) = r + (M : ℤ) • z) :
    ∃ yA yB : Fin n → ℤ, (fun i => ∑ j, A i j * yA j) = r ∧ (fun i => ∑ j, A i j * yB j) = r ∧
      yA + yB = xA + xB ∧
      ∀ j, (min (xA j) (xB j) ≤ yA j ∧ yA j ≤ max (xA j) (xB j)) ∧
        (min (xA j) (xB j) ≤ yB j ∧ yB j ≤ max (xA j) (xB j)) := by sorry

end IDPDilation
