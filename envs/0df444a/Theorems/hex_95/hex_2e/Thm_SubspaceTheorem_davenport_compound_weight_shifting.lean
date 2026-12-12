-- Prove2me | Theorems.hex_95.hex_2e.Thm_SubspaceTheorem_davenport_compound_weight_shifting
-- name    : SubspaceTheorem.davenport_compound_weight_shifting
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-11-28T15:12:44.664077+00:00
-- url     : https://prove2.me/theorems/952ed9d5-f577-5739-a999-b8b20770221a
-- title:
--   Davenport Weight-Shifting Lemma for Penultimate Lattice Hyperplanes
-- statement:
--   Let $N \ge 2$, let $S$ be a finite set of primes, and let $L_\infty \in M_N(\mathbb{R})$ and $L_p \in M_N(\mathbb{Q}_p)$ ($p \in S$) be unimodular matrices with zero-sum weights $\sum_{i=0}^{N-1} E_{i,\infty} + \sum_{p \in S}\sum_{i=0}^{N-1} E_{i,p} = 0$. Fix constants $C'_0, c'_1, \delta_1 > 0$.
--
--   Then there exist $Q_{\mathrm{shift}} \ge 2$ and $C_3 > 0$ such that for every $Q \ge Q_{\mathrm{shift}}$ and every linearly independent family $\mathbf{w}_0, \dots, \mathbf{w}_{N-1} \in \mathbb{Z}[1/S]^N$ with monotone gauges $0 < \mu_0 \le \dots \le \mu_{N-1}$, $\prod_{j=0}^{N-1} \mu_j \le C'_0$, penultimate gap $\mu_{N-1}/\mu_{N-2} \ge c'_1 Q^{\delta_1}$, and bounds $|(L_\infty \mathbf{w}_j)_i| \le \mu_j Q^{E_{i,\infty}}$, $\|(L_p \mathbf{w}_j)_i\|_p \le Q^{E_{i,p}}$, there exist scaling factors $\rho_0, \dots, \rho_{N-1} > 0$ with $\prod_{i=0}^{N-1} \rho_i = 1$ and $\mu_0^N / C'_0 \le \rho_i \le C'_0 / \mu_0^N$, and linearly independent $S$-integer vectors $\mathbf{w}'_0, \dots, \mathbf{w}'_{N-2} \in \mathbb{Z}[1/S]^N$ spanning the same hyperplane $\operatorname{span}_{\mathbb{Q}}\{\mathbf{w}_0, \dots, \mathbf{w}_{N-2}\}$, such that for all $0 \le j < N - 1$ and $0 \le i < N$,
--
--   $$|(L_\infty \mathbf{w}'_j)_i| \le C_3 Q^{-\delta_1 / N} \frac{Q^{E_{i,\infty}}}{\rho_i}, \qquad \|(L_p \mathbf{w}'_j)_i\|_p \le Q^{E_{i,p}}.$$
--
--   This implements Davenport's weight-shifting argument in the penultimate-gap setting without rounding errors, trading a large penultimate gap $\mu_{N-1}/\mu_{N-2} \ge c'_1 Q^{\delta_1}$ for uniform exponential decay $Q^{-\delta_1/N}$ on a basis of the hyperplane under shifted zero-sum archimedean weights.
--
--   **Formalization Note** $S$-integrality is formalized by `IsSIntVec` from `Definitions.Def_SubspaceTheorem_compound_lattice`.
-- source:
--   W. M. Schmidt, Diophantine Approximation, Springer, 1980, Chapter VI (§4, Lemma 4A); H. Davenport, On a theorem of Furtwängler, J. London Math. Soc. 30 (1955), 186–195; E. Bombieri and W. Gubler, Heights in Diophantine Geometry, Cambridge, 2006, Lemma C.2.9.

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

set_option autoImplicit false

namespace SubspaceTheorem

theorem davenport_compound_weight_shifting
    (N : ℕ) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin N) (Fin N) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin N) (Fin N) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (E_inf : Fin N → ℝ) (E_p : ℕ → Fin N → ℚ)
    (hsum : (∑ i : Fin N, E_inf i) + (∑ p ∈ S, ∑ i : Fin N, (E_p p i : ℝ)) = 0)
    (C0' c1' δ1 : ℝ) (hC0' : 0 < C0') (hc1' : 0 < c1') (hδ1 : 0 < δ1) :
    ∃ (Q_shift : ℕ) (C3 : ℝ),
      2 ≤ Q_shift ∧ 0 < C3 ∧
      ∀ (Q : ℕ), Q_shift ≤ Q → ∀ (w : Fin N → Fin N → ℚ) (μ : Fin N → ℝ),
        LinearIndependent ℚ w →
        (∀ j : Fin N, 0 < μ j) →
        Monotone μ →
        (∏ j : Fin N, μ j ≤ C0') →
        (c1' * (Q : ℝ) ^ δ1 ≤ μ ⟨N - 1, by omega⟩ / μ ⟨N - 2, by omega⟩) →
        (∀ j : Fin N, IsSIntVec S (w j)) →
        (∀ j i : Fin N, |L_inf.mulVec (fun r => (w j r : ℝ)) i| ≤ μ j * (Q : ℝ) ^ (E_inf i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin N, ‖(L_p p).mulVec (fun r => (w j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) →
        ∃ (ρ : Fin N → ℝ) (w' : Fin (N - 1) → Fin N → ℚ),
          (∀ i : Fin N, 0 < ρ i) ∧
          (∏ i : Fin N, ρ i = 1) ∧
          (∀ i : Fin N, μ ⟨0, by omega⟩ ^ N / C0' ≤ ρ i ∧ ρ i ≤ C0' / μ ⟨0, by omega⟩ ^ N) ∧
          LinearIndependent ℚ w' ∧
          Submodule.span ℚ (Set.range w') = Submodule.span ℚ (w '' {j : Fin N | j.1 < N - 1}) ∧
          (∀ j : Fin (N - 1), IsSIntVec S (w' j)) ∧
          (∀ j : Fin (N - 1), ∀ i : Fin N,
            |L_inf.mulVec (fun r => (w' j r : ℝ)) i| ≤
              C3 * (Q : ℝ) ^ (-δ1 / (N : ℝ)) * ((Q : ℝ) ^ (E_inf i) / ρ i)) ∧
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j : Fin (N - 1), ∀ i : Fin N,
              ‖(L_p p).mulVec (fun r => (w' j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (E_p p i : ℝ)) := by
  sorry

end SubspaceTheorem
