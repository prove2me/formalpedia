-- Prove2me | Theorems.hex_5a.hex_7c.Thm_Gram_MatrixProof_main
-- name    : Gram.MatrixProof.main
-- status  : Open
-- author  : @Mahmoud Fakhry
-- created : 2026-12-19T04:50:30.064711+00:00
-- url     : https://prove2.me/theorems/5a7c7763-c578-58c3-9354-27625a6fc562
-- title:
--   Theorem 1. Sharp even frame potential for a prescribed matrix
-- statement:
--   Let $k\ge2$ be an integer and let $A$ be a nonzero real symmetric positive semidefinite matrix on a finite coordinate set $I$ of size $d$. A feasible law has finitely many atoms, nonnegative masses of sum one, and uncentred second moment $A$. Its energy $E_k$ is the mean of the $2k$th power of the inner product of two independent samples.
--
--   There is an orthogonal $U$ diagonalizing $A$ with spectrum $l$, a nonnegative vector $b$ with $l\cdot b=1$, and an attaining law $X_*$ using at most $\binom{d+2k-1}{2k}$ atoms. Write $Y=UX$, $r(y)=\sum_i b_i y_i^2$, $M(Y)=\mathbb E Y^{\otimes 2k}$ and $T=M(UX_*)$. Then $r(UX_*)=1$ and for every feasible $X$ the minimum $L=E_k(X_*)$ satisfies
--   $$
--   E_k(X)-L=\|M(Y)-T\|_F^2+2L\mathbb E[r(Y)^k-1-k(r(Y)-1)].
--   $$
--   The remainder after the squared tensor distance is at least $2L(k-1)\operatorname{Var}(r(Y))$. Equality in the energy minimum holds exactly for $M(Y)=T$. For every finite reference $(w_s,z_s)$ representing the Euclidean power, $b$ minimizes $H(a)=\sum_s w_s(\sum_i a_i^2z_{si}^2)^k$ on $l\cdot a=1$, and $L=1/H(b)$.
-- source:
--   Mahmoud Fakhry, Sharp even frame potentials with a prescribed second moment, manuscript (2026), Theorem 1, pp. 2–4 and Section 7, p. 5

import Definitions.hex_35.hex_3c.Def_GramFrameMatrixModel
open Gram.MatrixProof
variable {I : Type} [Fintype I] [DecidableEq I]

theorem Gram.MatrixProof.main (k : ℕ) (hk : 2 ≤ k) (A : Mat I) (ha : PSD A) (hn : A ≠ 0) :
    Fintype.card (Sym I (2*k)) = Nat.choose (Fintype.card I + 2*k - 1) (2*k) ∧
    ∃ (U : Mat I) (l b : I → ℝ) (L : ℝ) (p : Sym I (2*k) → ℝ) (X : Sym I (2*k) → I → ℝ),
      Orth U ∧ (∀ i, 0 ≤ l i) ∧ (∀ x, bil A x x = rad l (act U x)) ∧
      WithMatrix A p X ∧ energy (2*k) p X = L ∧ Optimal k l b L p (act U ∘ X) ∧
      (∀ (S : Type) [Fintype S] (w : S → ℝ) (Z : S → I → ℝ), Ref k w Z →
        L = (obj k w Z b)⁻¹ ∧ ∀ y, dot l y = 1 → obj k w Z b ≤ obj k w Z y) ∧
      ∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), WithMatrix A q Y →
        L ≤ energy (2*k) q Y ∧
        (energy (2*k) q Y = L ↔ moment (2*k) q (act U ∘ Y) = moment (2*k) p (act U ∘ X)) ∧
        (energy (2*k) q Y - L = gap (2*k) q (act U ∘ Y) p (act U ∘ X) +
          2 * L * ∑ t, q t * (rad b (act U (Y t))^k - 1 - k * (rad b (act U (Y t))-1))) ∧
        gap (2*k) q (act U ∘ Y) p (act U ∘ X) +
          2*L*((k:ℝ)-1) * (∑ t, q t * (rad b (act U (Y t))-1)^2) ≤ energy (2*k) q Y - L := by sorry
