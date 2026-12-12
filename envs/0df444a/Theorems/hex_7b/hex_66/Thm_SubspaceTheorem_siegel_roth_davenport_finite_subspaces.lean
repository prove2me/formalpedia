-- Prove2me | Theorems.hex_7b.hex_66.Thm_SubspaceTheorem_siegel_roth_davenport_finite_subspaces
-- name    : SubspaceTheorem.siegel_roth_davenport_finite_subspaces
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T11:39:42.637499+00:00
-- url     : https://prove2.me/theorems/7b66a341-050a-49c4-bd05-809f4e81e520
-- title:
--   Finiteness of Davenport Gap Subspaces via Siegel's Lemma and Roth's Index Theorem
-- statement:
--   Let $n \ge 2$, let $S$ be a finite set of primes, and let $L_{\infty} \in M_n(\mathbb{R})$ and $L_p \in M_n(\mathbb{Q}_p)$ ($p \in S$) be unimodular matrices with $\mathbb{Q}$-algebraic entries, with rational weights $e_{i,\infty}, e_{i,p}$ summing to at most $-\eta < 0$. Fix any height cutoff $H_1 \ge 2$ and Minkowski–Davenport parameters $C_0, c_1, \delta_1 > 0$. Then there exists a finite set $T$ of proper $\mathbb{Q}$-subspaces of $\mathbb{Q}^n$ covering every minimal $S$-adic Davenport gap subspace $\operatorname{span}_{\mathbb{Q}}\{\mathbf{v}_1, \dots, \mathbf{v}_k\}$ ($1 \le k < n$) arising at any scale $Q \ge H_1$ with $\prod_{j=1}^n \lambda_j \le C_0$ and $\lambda_{k+1} / \lambda_k \ge c_1 Q^{\delta_1}$.
--
--   This is the Diophantine auxiliary-polynomial pillar of Schlickewei's proof (combining Siegel's lemma over the finite coefficient fields $K_{\infty}, K_p$, Roth's multilinear index theorem, and Schmidt's compound exterior-power reduction): the Plücker coordinates $\mathbf{v}_1 \wedge \dots \wedge \mathbf{v}_k$ of minimal gap bases satisfy an $S$-adic compound inequality, and an infinite sequence of distinct such subspaces at rapidly separating scales would violate Roth's index bound for the Siegel auxiliary polynomial.
--
--   **Formalization Note** Every hypothesis on `(v, lam, k)` matches the output of `SubspaceTheorem.s_adic_davenport_minima_reduction`, including the minimality condition ensuring `span ℚ {v j | j < k}` captures all small-gauge lattice vectors below `lam ⟨k, hkn⟩`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Lecture Notes in Mathematics 785, Springer, 1980, Chapter VI (§§4–8, Theorems 1D and 3A); H. P. Schlickewei, Arch. Math. 29 (1977), 267–270; E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge, 2006, Chapter 7 (§§7.3–7.5).

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace SubspaceTheorem

theorem siegel_roth_davenport_finite_subspaces
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 : ℕ) (hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) →
          ∃ V ∈ T, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  sorry

end SubspaceTheorem
