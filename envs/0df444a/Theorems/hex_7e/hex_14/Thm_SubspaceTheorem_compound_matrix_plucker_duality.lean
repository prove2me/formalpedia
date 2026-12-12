-- Prove2me | Theorems.hex_7e.hex_14.Thm_SubspaceTheorem_compound_matrix_plucker_duality
-- name    : SubspaceTheorem.compound_matrix_plucker_duality
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-28T15:12:37.555844+00:00
-- url     : https://prove2.me/theorems/7e14447c-110a-4195-9dbd-b4f93d73ed01
-- title:
--   Compound Matrix Algebraic Properties and Plücker Hyperplane Duality
-- statement:
--   Let $n \ge 2$, $1 \le k < n$, $r = n - k$, and $N = \binom{n}{r}$. Suppose $S$ is a finite set of primes, and $L_\infty \in M_n(\mathbb{R})$ and $L_p \in M_n(\mathbb{Q}_p)$ ($p \in S$) are unimodular matrices ($\det = 1$) whose entries are algebraic over $\mathbb{Q}$. Then:
--
--   1. $N \ge 2$, and the $r$-th compound matrices $L_\infty^{(r)} \in M_N(\mathbb{R})$ and $L_p^{(r)} \in M_N(\mathbb{Q}_p)$ ($p \in S$) remain unimodular ($\det = 1$) with all entries algebraic over $\mathbb{Q}$.
--
--   2. There exists a Plücker recovery map $\operatorname{recover} : \mathcal{S}(\mathbb{Q}^N) \to \mathcal{S}(\mathbb{Q}^n)$ on subspaces such that for every basis $\mathbf{v}_0, \dots, \mathbf{v}_{n-1}$ of $\mathbb{Q}^n$, letting $H^{(r)} = \operatorname{span}_{\mathbb{Q}}\{\mathbf{v}_J : J \neq J_{\max}\} \subset \mathbb{Q}^N$ ($J_{\max} = \{k, \dots, n-1\}$), we have
--
--   $$\operatorname{recover}(H^{(r)}) = \operatorname{span}_{\mathbb{Q}}\{\mathbf{v}_0, \dots, \mathbf{v}_{k-1}\} \subsetneq \mathbb{Q}^n.$$
--
--   This encapsulates the exterior-power algebraic invariance (Cauchy–Binet for compound matrices) and Plücker duality needed to reduce $k$-dimensional subspaces in $\mathbb{Q}^n$ to hyperplanes in $\mathbb{Q}^N$.
--
--   **Formalization Note** Ordered $r$-subsets are indexed by `Fin r ↪o Fin n` and transported to `Fin N` (`N = Fintype.card (Fin r ↪o Fin n)`) using `compoundMatrixFin` and `compoundHyperplaneFin` from `Definitions.Def_SubspaceTheorem_compound_lattice`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Lecture Notes in Mathematics 785, Springer, 1980, Chapter IV (§§1–4, Lemmas 1A–4C) and Chapter VI (§4); E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge, 2006, Appendix C.2 / §7.3.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

set_option autoImplicit false

namespace SubspaceTheorem

theorem compound_matrix_plucker_duality
    (n : ℕ) (hn : 2 ≤ n)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_alg : ∀ i j, IsAlgebraic ℚ (L_inf i j))
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_alg : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ i j, IsAlgebraic ℚ (L_p p i j))
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1) :
    let r : ℕ := n - k
    let N : ℕ := Fintype.card (Fin r ↪o Fin n)
    2 ≤ N ∧
    (compoundMatrixFin (r := r) L_inf).det = 1 ∧
    (∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) L_inf i j)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
      (compoundMatrixFin (r := r) (L_p p)).det = 1 ∧
      ∀ i j, IsAlgebraic ℚ (compoundMatrixFin (r := r) (L_p p) i j)) ∧
    ∃ recover : Submodule ℚ (Fin N → ℚ) → Submodule ℚ (Fin n → ℚ),
      ∀ v : Fin n → Fin n → ℚ, LinearIndependent ℚ v →
        recover (compoundHyperplaneFin hkn v) = Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ∧
        Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≠ ⊤ := by
  sorry

end SubspaceTheorem
