-- Prove2me | Theorems.hex_9e.hex_d6.Thm_CovariantLearning_lemma_11
-- name    : CovariantLearning.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:23.624394+00:00
-- url     : https://prove2.me/theorems/9ed62777-cb92-56ba-aa37-fa4460561cb6
-- title:
--   Lemma 11 — weak Schur sampling concentration, Young-window mass bounds and D_∆ = O_d(k^{d⁴−d²}∆^{d²−1})
-- statement:
--   **Lemma 11** (compression of Schur sectors), arXiv:2609.39280v1, p. 34. For `λ` sampled by weak Schur sampling of `ρ^{⊗k}` and `p = spec(ρ)` (nonincreasing): (212) `Prob[‖λ/k - p‖₁ ≥ d/√k + t] ≤ exp(-k t²/(2d²))` for `t ≥ 0`; (213) `c^SW_d = (a_d - d)²/(2d²) > 0`, `a_d = √(d(d+1))`; (214) `1 - Tr P_{k,d}(∆)/d^k ≤ e^{-c^SW_d ∆}` for `∆ ≥ 1`; (215) `Tr[P_{k,d}(∆) ρ^{⊗k}] ≤ exp(-(k/(2d²)) [‖ρ - 1/d‖₁ - (a_d + d)√(∆/k)]₊²)` for `∆ ≥ 1`; (216) `D_∆ = O_d(k^{d⁴-d²} ∆^{d²-1})` for `k ≥ 1`, `∆ ≥ 1`.
--
--   Differences from the source:
--   - generalization: the section fixes d ≥ 2 → stated for every d ≥ 1; reason: the d = 1 case is trivial and the statement specializes to d ≥ 2
--   - encoding: P_λ = U_Sch†(1 ⊗ 1)U_Sch (Eq. (20)), d_λ, m^{(d)}_λ, Kronecker coefficients → the published isotypic projectors, Specht/Schur module dimensions and characters of QAlgorithms.Schur; g_{µαν} = (1/k!)Σ_σ χ_µχ_αχ_ν; reason: the isotypic projector equals the Young projector; Kronecker coefficients by the character formula
--   - encoding: spec(ρ) padded with zeros, nonincreasing → the Mathlib sorted eigenvalue list (eigenvalues₀, antitone) of the Hermitian ρ; reason: same vector
-- source:
--   arXiv:2609.39280v1, Lemma 11, p. 34

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 11** (compression of Schur sectors), arXiv:2609.39280v1, p. 34. For `λ` sampled by weak
Schur sampling of `ρ^{⊗k}` and `p = spec(ρ)` (nonincreasing):
(212) `Prob[‖λ/k - p‖₁ ≥ d/√k + t] ≤ exp(-k t²/(2d²))` for `t ≥ 0`;
(213) `c^SW_d = (a_d - d)²/(2d²) > 0`, `a_d = √(d(d+1))`;
(214) `1 - Tr P_{k,d}(∆)/d^k ≤ e^{-c^SW_d ∆}` for `∆ ≥ 1`;
(215) `Tr[P_{k,d}(∆) ρ^{⊗k}] ≤ exp(-(k/(2d²)) [‖ρ - 1/d‖₁ - (a_d + d)√(∆/k)]₊²)` for `∆ ≥ 1`;
(216) `D_∆ = O_d(k^{d⁴-d²} ∆^{d²-1})` for `k ≥ 1`, `∆ ≥ 1`. -/
theorem lemma_11 (d : ℕ) (hd : 1 ≤ d) :
    let a : ℝ := Real.sqrt ((d : ℝ) * (d + 1))
    let cSW : ℝ := (a - d) ^ 2 / (2 * (d : ℝ) ^ 2)
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ∀ hρ : IsDensity ρ, ∀ t : ℝ, 0 ≤ t →
      ∑ μ ∈ Finset.univ.filter (fun μ : QAlgorithms.Schur.Partition d k =>
          (d : ℝ) / Real.sqrt k + t ≤
            ∑ i, |(rowsOf μ i : ℝ) / k - specSorted hρ.1.isHermitian i|),
        wssProb ρ μ ≤ Real.exp (-(k : ℝ) * t ^ 2 / (2 * (d : ℝ) ^ 2))) ∧
    0 < cSW ∧
    (∀ k : ℕ, 1 ≤ k → ∀ Δ : ℝ, 1 ≤ Δ →
      1 - (Pkd d k Δ).trace.re / (d : ℝ) ^ k ≤ Real.exp (-cSW * Δ)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensity ρ → ∀ Δ : ℝ, 1 ≤ Δ →
      (Pkd d k Δ * tpow k ρ).trace.re ≤
        Real.exp (-((k : ℝ) / (2 * (d : ℝ) ^ 2)) *
          (max 0 (traceNorm (ρ - ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) -
            (a + d) * Real.sqrt (Δ / k))) ^ 2)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∀ Δ : ℝ, 1 ≤ Δ →
      Ddelta d k Δ ≤ C * (k : ℝ) ^ (d ^ 4 - d ^ 2) * Δ ^ (d ^ 2 - 1)) := by sorry

end CovariantLearning
