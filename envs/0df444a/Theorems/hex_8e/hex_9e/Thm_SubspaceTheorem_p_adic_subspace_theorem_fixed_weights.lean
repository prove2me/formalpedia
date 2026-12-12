-- Prove2me | Theorems.hex_8e.hex_9e.Thm_SubspaceTheorem_p_adic_subspace_theorem_fixed_weights
-- name    : SubspaceTheorem.p_adic_subspace_theorem_fixed_weights
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-27T07:17:58.802335+00:00
-- url     : https://prove2.me/theorems/8e9e8c03-138a-4077-9d34-ca7f6c7837d0
-- title:
--   $p$-adic Subspace Theorem (Normalized Fixed-Weight Form)
-- statement:
--   Let $n \ge 2$ be an integer and let $S$ be a finite set of prime numbers. Suppose $L_{1,\infty}, \dots, L_{n,\infty}$ are $n$ linear forms in $n$ variables with real algebraic coefficients and determinant $\det(L_{\infty}) = 1$, and for each prime $p \in S$, suppose $L_{1,p}, \dots, L_{n,p}$ are $n$ linear forms in $n$ variables with $\mathbb{Q}$-algebraic coefficients in $\mathbb{Q}_p$ and determinant $\det(L_p) = 1$. Let $e_{i,\infty} \in \mathbb{Q}$ ($1 \le i \le n$) and $e_{i,p} \in \mathbb{Q}$ ($p \in S$, $1 \le i \le n$) be fixed rational exponents, and let $\eta > 0$ be a rational number satisfying
--
--   $$
--   \sum_{i=1}^{n} e_{i,\infty} \;+\; \sum_{p \in S} \sum_{i=1}^{n} e_{i,p} \;\le\; -\eta.
--   $$
--
--   Then there exists a finite collection $T$ of proper linear subspaces of $\mathbb{Q}^n$ such that every nonzero integer vector $\mathbf{x} = (x_1, \dots, x_n) \in \mathbb{Z}^n \setminus \{\mathbf{0}\}$ satisfying the simultaneous system of inequalities
--
--   $$
--   |L_{i,\infty}(\mathbf{x})| \le \|\mathbf{x}\|_{\infty}^{e_{i,\infty}} \quad (1 \le i \le n), \qquad |L_{i,p}(\mathbf{x})|_p \le \|\mathbf{x}\|_{\infty}^{e_{i,p}} \quad (p \in S,\; 1 \le i \le n)
--   $$
--
--   lies in at least one subspace $V \in T$, where $|\cdot|_p$ denotes the normalized $p$-adic absolute value ($|p|_p = p^{-1}$) and $\|\mathbf{x}\|_{\infty} = \max_{1 \le j \le n} |x_j|$.
--
--   This fixed-weight, unimodular formulation is the standard geometry-of-numbers normal form used in proofs of Schmidt's and Schlickewei's Subspace Theorems via Mahler's theory of successive minima on adelic parallelepipeds.
--
--   **Formalization Note** Unimodularity is expressed by `L_inf.det = 1` and `(L_p p).det = 1`, and algebraicity over $\mathbb{Q}$ is stated with Mathlib's `IsAlgebraic ℚ`. Each rational exponent `e_inf i` and `e_p p i` is coerced to `ℝ` in the power `‖x‖_∞ ^ (e : ℝ)`. Proper subspaces of $\mathbb{Q}^n$ are modeled as submodules `V : Submodule ℚ (Fin n → ℚ)` with `V ≠ ⊤`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Lecture Notes in Mathematics 785, Springer, 1980, Chapter VI, §3 (pp. 155–158); H. P. Schlickewei, The p-adic Thue–Siegel–Roth–Schmidt theorem, Arch. Math. 29 (1977), 267–270; E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge University Press, 2006, Chapter 7 (§7.3).

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

namespace SubspaceTheorem

theorem p_adic_subspace_theorem_fixed_weights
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
    ∃ (T : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 →
        (∀ i : Fin n, |L_inf.mulVec (fun j => (x j : ℝ)) i| ≤
          ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (e_inf i : ℝ)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i : Fin n, ‖(L_p p).mulVec (fun j => (x j : ℚ_[p])) i‖ ≤
            ((Finset.univ.sup (fun j => (x j).natAbs) : ℕ) : ℝ) ^ (e_p p i : ℝ)) →
        ∃ V ∈ T, (fun j => (x j : ℚ)) ∈ V := by sorry

end SubspaceTheorem
