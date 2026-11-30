-- Prove2me | Theorems.hex_8e.hex_f0.Thm_SubspaceTheorem_s_adic_davenport_minima_reduction
-- name    : SubspaceTheorem.s_adic_davenport_minima_reduction
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T11:39:42.951246+00:00
-- url     : https://prove2.me/theorems/8ef06bfd-4a3c-4bbb-b156-11ae9406e278
-- title:
--   S-Adic Minkowski Second Theorem and Davenport Successive-Minima Basis
-- statement:
--   Let $n \ge 2$, let $S$ be a finite set of primes, and let $L_{\infty} \in M_n(\mathbb{R})$ and $L_p \in M_n(\mathbb{Q}_p)$ ($p \in S$) be unimodular matrices with $\mathbb{Q}$-algebraic entries. Suppose $e_{i,\infty}, e_{i,p} \in \mathbb{Q}$ satisfy $\sum_{i=1}^n e_{i,\infty} + \sum_{p \in S} \sum_{i=1}^n e_{i,p} \le -\eta < 0$, and shift the archimedean exponents to $\tilde{e}_{i,\infty} = e_{i,\infty} + \frac{E_{\mathrm{exc}}}{n}$ where $E_{\mathrm{exc}} = -\bigl(\sum_i e_{i,\infty} + \sum_{p,i} e_{i,p}\bigr) \ge \eta$ so that the shifted weights sum to zero. Then there exist a threshold $H_1 \ge 2$ and constants $C_0, c_1, \delta_1 > 0$ such that for every nonzero solution $\mathbf{x} \in \mathbb{Z}^n$ with $Q = \|\mathbf{x}\|_\infty \ge H_1$, the $S$-adic lattice $\Lambda(Q) = \{\mathbf{y} \in \mathbb{Z}[1/S]^n : |L_{i,p}(\mathbf{y})|_p \le Q^{e_{i,p}}\}$ and normalized convex body $|L_{i,\infty}(\mathbf{y})| \le Q^{\tilde{e}_{i,\infty}}$ admit a basis $\mathbf{v}_1, \dots, \mathbf{v}_n \in \Lambda(Q)$ with successive minima $0 < \lambda_1 \le \dots \le \lambda_n$ satisfying $\prod_{j=1}^n \lambda_j \le C_0$ and a splitting index $1 \le k < n$ such that $\lambda_{k+1} > Q^{-\eta/n}$, a power gap $\lambda_{k+1} / \lambda_k \ge c_1 Q^{\delta_1}$ holds, and every lattice vector in $\Lambda(Q)$ of archimedean gauge strictly less than $\lambda_{k+1}$ lies in $\operatorname{span}_{\mathbb{Q}}\{\mathbf{v}_1, \dots, \mathbf{v}_k\}$.
--
--   This captures the geometry-of-numbers half of Schlickewei's proof (Minkowski's Second Theorem on $S$-adic lattices combined with Davenport's minima-separation argument): because $\mathbf{x}$ witnesses $\lambda_1 \le Q^{-\eta/n}$ while $\prod_{j=1}^n \lambda_j \asymp 1$, the successive minima necessarily split with a polynomial gap above $Q^{-\eta/n}$, trapping every qualifying solution of height $Q$ in a minimal proper subspace of rank $k < n$.
--
--   **Formalization Note** Membership in $\mathbb{Z}[1/S]^n$ is expressed by the existence of a positive integer denominator $d \ge 1$ whose prime factors all lie in $S$, and `0`-indexed `Fin n` indices place the splitting gap between `lam ⟨k - 1, _⟩` and `lam ⟨k, hkn⟩`.
-- source:
--   H. P. Schlickewei, The p-adic Thue–Siegel–Roth–Schmidt theorem, Arch. Math. 29 (1977), 267–270, Lemmas 1–2; W. M. Schmidt, Diophantine Approximation, Springer, 1980, Chapter VI (§2); E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge, 2006, Theorem C.2.11.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace SubspaceTheorem

theorem s_adic_davenport_minima_reduction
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
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η) :
    ∃ (H1 : ℕ) (C0 c1 δ1 : ℝ),
      2 ≤ H1 ∧ 0 < C0 ∧ 0 < c1 ∧ 0 < δ1 ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        H1 ≤ Finset.univ.sup (fun j => (x j).natAbs) →
        (∀ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i| ≤
          ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (e_inf i : ℝ)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i : Fin n, ‖(L_p p).mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
            ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (e_p p i : ℝ)) →
        let Q : ℕ := Finset.univ.sup (fun j => (x j).natAbs)
        let e_tilde : Fin n → ℝ := fun i =>
          (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
        ∃ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v ∧
          (∀ j : Fin n, 0 < lam j) ∧
          Monotone lam ∧
          (∏ j : Fin n, lam j ≤ C0) ∧
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) ∧
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) ∧
          (∀ j : Fin n, ∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
            ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * v j r = z) ∧
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) ∧
          (∀ y : Fin n → ℚ,
            (∃ d : ℕ, 0 < d ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∈ S) ∧
              ∀ r : Fin n, ∃ z : ℤ, (d : ℚ) * y r = z) →
            (∀ (p : ℕ) (hp : p ∈ S),
              haveI : Fact p.Prime := ⟨hS p hp⟩
              ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
            (∀ i : Fin n, |L_inf.mulVec (fun r => (y r : ℝ)) i| < lam ⟨k, hkn⟩ * (Q : ℝ) ^ (e_tilde i)) →
            y ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k})) := by
  sorry

end SubspaceTheorem
