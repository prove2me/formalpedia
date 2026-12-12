-- Prove2me | Theorems.hex_7f.hex_ff.Thm_SubspaceTheorem_shifted_weight_grid_discretization
-- name    : SubspaceTheorem.shifted_weight_grid_discretization
-- status  : Disproved
-- author  : @Shiv__0
-- created : 2026-11-28T15:12:39.888749+00:00
-- url     : https://prove2.me/theorems/7fff1c98-7430-409f-85dc-ea23fc91433a
-- title:
--   Compactness Discretization of Shifted Compound Archimedean Weights
-- statement:
--   Let $N \ge 2$, let $S$ be a finite set of primes, and let $L_\infty \in M_N(\mathbb{R})$ and $L_p \in M_N(\mathbb{Q}_p)$ ($p \in S$) be unimodular matrices with zero-sum weights $\sum_{i=0}^{N-1} E_{i,\infty} + \sum_{p \in S}\sum_{i=0}^{N-1} E_{i,p} = 0$. Fix constants $C'_0, C_3, \delta_1 > 0$.
--
--   Then there exist a threshold $Q_{\mathrm{grid}} \ge 2$, an exponent $\delta' > 0$, and an explicit finite grid $\mathcal{G} \subset \mathbb{Q}^N$ of rational weight tuples satisfying $\sum_{i=0}^{N-1} q_i + \sum_{p \in S}\sum_{i=0}^{N-1} E_{i,p} = 0$ for every $q \in \mathcal{G}$, such that for every $Q \ge Q_{\mathrm{grid}}$, every nonzero $\mathbf{w}_0 \in \mathbb{Z}[1/S]^N$ with $|(L_\infty \mathbf{w}_0)_i| \le \mu_0 Q^{E_{i,\infty}}$ and $\|(L_p \mathbf{w}_0)_i\|_p \le Q^{E_{i,p}}$, and any scaling vector $\rho \in \mathbb{R}_{>0}^N$ bounded by $\mu_0^N / C'_0 \le \rho_i \le C'_0 / \mu_0^N$, there exists a rational tuple $q \in \mathcal{G}$ such that for every $0 \le i < N$,
--
--   $$C_3 Q^{-\delta_1 / N} \frac{Q^{E_{i,\infty}}}{\rho_i} \le Q^{-\delta'} Q^{q_i}.$$
--
--   This combines the product-formula lower bound on the shortest nonzero $S$-adic lattice vector (which traps $\frac{\log \rho_i}{\log Q}$ inside a compact box $[-R, R]^N$ independent of $Q$) with a finite rational $\varepsilon$-net preserving the zero-sum weight condition.
--
--   **Formalization Note** $S$-integrality is formalized via `IsSIntVec` from `Definitions.Def_SubspaceTheorem_compound_lattice`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Springer, 1980, Chapter VI (§5); H. P. Schlickewei, The p-adic Thue–Siegel–Roth–Schmidt theorem, Arch. Math. 29 (1977), 267–270.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

set_option autoImplicit false

namespace SubspaceTheorem

theorem shifted_weight_grid_discretization
    (N : ℕ) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ)
    (hsum : (∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0)
    (C0' C3 δ1 : ℝ) (hC0' : 0 < C0') (hC3 : 0 < C3) (hδ1 : 0 < δ1) :
    ∃ (Q_grid : ℕ) (δ' : ℝ) (Grid : Finset (Fin N → ℚ)),
      2 ≤ Q_grid ∧ 0 < δ' ∧
      (∀ q ∈ Grid, (∑ i : Fin N, q i) + (∑ p ∈ S, ∑ i : Fin N, E_p p i) = 0) ∧
      ∀ (Q : ℕ), Q_grid ≤ Q → ∀ (w0 : Fin N → ℚ) (μ0 : ℝ) (ρ : Fin N → ℝ),
        w0 ≠ 0 → 0 < μ0 → IsSIntVec S w0 →
        (∀ i : Fin N, |L_inf.mulVec (fun r => (w0 r : ℝ)) i| ≤ μ0 * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ i : Fin N, ‖(L_p p).mulVec (fun r => (w0 r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
        (∀ i : Fin N, μ0 ^ N / C0' ≤ ρ i ∧ ρ i ≤ C0' / μ0 ^ N) →
        ∃ q ∈ Grid, ∀ i : Fin N,
          C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E_inf i) / ρ i) ≤
            (Q : ℝ) ^ (-δ') * (Q : ℝ) ^ (q i : ℝ) := by
  sorry

end SubspaceTheorem
