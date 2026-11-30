-- Prove2me | Theorems.hex_57.hex_89.Thm_IDPDilation_dyadic_averaging
-- name    : IDPDilation.dyadic_averaging
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:21:46.724178+00:00
-- url     : https://prove2.me/theorems/57892272-4e85-51b8-b775-ea74eb61cabb
-- title:
--   Dyadic averaging of $2^\ell$ solutions on a dilated grid (Ligthart, proof of Claim 17.1)
-- statement:
--   Let $\mathcal A$ be a class of integer constraint matrices that is closed under inverting columns and has the IDP after an $N$-dilation, $N\ge1$. Let $A\in\mathcal A$ be $m\times n$, $r\in\mathbb Z^m$ and $\ell\ge0$. Consider $2^\ell$ integral solutions $x_s$, indexed by binary strings $s\in\{0,1\}^\ell$, that lie on a $2^\ell N$-dilated grid around $r$ with zero total offset:
--
--   $$Ax_s=r+2^{\ell}N\,z_s,\qquad \sum_{s}z_s=0,\qquad z_s\in\mathbb Z^m.$$
--
--   Then there are integral $y_s$, $s\in\{0,1\}^\ell$, with the following properties.
--
--   1. Every $y_s$ is a solution at $r$: $$Ay_s=r.$$
--   2. The sum is preserved: $\sum_sy_s=\sum_sx_s$.
--   3. Coordinatewise bounds are preserved: if $\ell_j\le x_{s,j}\le u_j$ for all $s$, then $\ell_j\le y_{s,j}\le u_j$ for all $s$.
--
--   By separability, the $y_s$ are at least as good as the $x_s$ for every separable convex objective. In Ligthart's proof of periodic convexity of value functions (Lemma 17), this step turns a bounded zero-sum family of solutions on the grid $r+M\mathbb Z^d$ into solutions at $r$. That is the key inequality behind convex extensibility of $z\mapsto\min\{f(x):Ax=r+Mz\}$.
--
--   **Formalization Note** The $2^\ell$ solutions are indexed by `Fin ℓ → Bool`. The source's refinement relation $\prec_r$ is represented by properties 2 and 3.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 16-17, proof of Claim 17.1 (second step: with M = 2^ℓ·N, repeatedly take pairwise averages via Lemma 6 along a partition of [2^ℓ] into blocks of size 2^l, l = 0..ℓ, until all right-hand sides equal r; Figure 1b). Uses the platform definitions IDPAfterDilation and ClosedUnderInvertingColumns.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra

namespace IDPDilation

open FourBlockIP.FPT

theorem dyadic_averaging (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r : Fin m → ℤ) (ℓ : ℕ)
    (x : (Fin ℓ → Bool) → Fin n → ℤ) (z : (Fin ℓ → Bool) → Fin m → ℤ) (hz : ∑ s, z s = 0)
    (hx : ∀ s, (fun i => ∑ j, A i j * x s j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • z s) :
    ∃ y : (Fin ℓ → Bool) → Fin n → ℤ, (∀ s, (fun i => ∑ j, A i j * y s j) = r) ∧
      ∑ s, y s = ∑ s, x s ∧
      ∀ j (lo hi : ℤ), (∀ s, lo ≤ x s j ∧ x s j ≤ hi) → ∀ s, lo ≤ y s j ∧ y s j ≤ hi := by sorry

end IDPDilation
