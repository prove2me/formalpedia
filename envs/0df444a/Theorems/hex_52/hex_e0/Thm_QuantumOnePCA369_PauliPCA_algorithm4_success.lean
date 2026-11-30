-- Prove2me | Theorems.hex_52.hex_e0.Thm_QuantumOnePCA369_PauliPCA_algorithm4_success
-- name    : QuantumOnePCA369.PauliPCA.algorithm4_success
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:49.60208+00:00
-- url     : https://prove2.me/theorems/52e0485f-e453-5b46-885d-3ac5d90dfb9e
-- title:
--   Success probability of Algorithm 4
-- statement:
--   There is a universal constant $C_M$ such that the following holds. Let $n\ge1$ and let $\rho$ be an $n$-qubit density matrix with a unit eigenvector $|\psi\rangle$, $\rho|\psi\rangle=\lambda|\psi\rangle$, $\lambda\ge1-\eta$, such that
--
--   $$\langle w|\rho|w\rangle \le (\lambda-\Delta)\,\|w\|^2\qquad\text{for all } w\perp\psi$$
--
--   (i.e. $\lambda$ is the top eigenvalue, of multiplicity one, with spectral gap at least $\Delta$). Let $\Delta,\eta,\varepsilon,\delta>0$ with $\varepsilon\le\eta$. Then, for every exact eigensolver used as spectral primitive, Algorithm 4 run with parameters $n,\Delta,\eta,\varepsilon,\delta$ and constant $C_M$ outputs $|\hat\psi\rangle$ with
--
--   $$\Pr\big[\,|\langle\hat\psi|\psi\rangle|^2\ge 1-\varepsilon\,\big]\ \ge\ 1-\delta .$$
--
--   This is the accuracy statement of Lemma 4.3, isolated from its (deterministic) purity and copy-count parts.
--
--   **Formalization Note** The probability is over the internal randomness of Algorithm 3 (the pairs $(A_r,c_r)$) and the Born-rule outcomes of the independent single-copy Pauli measurements.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 4.2, Algorithm 4 (p. 15) and Lemma 4.3 (pp. 15–17)

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning

namespace QuantumOnePCA369.PauliPCA

theorem algorithm4_success :
    ∃ CM : ℝ, ∀ (ch : SpectralChooser) (n : ℕ) (ρ : Matrix (Bits n) (Bits n) ℂ)
      (ψ : Bits n → ℂ) (lam Δ η ε δ : ℝ),
      1 ≤ n → IsDensity ρ → normSq2 ψ = 1 → ρ.mulVec ψ = (lam : ℂ) • ψ → 1 - η ≤ lam →
      (∀ w : Bits n → ℂ, braket ψ w = 0 →
        (braket w (ρ.mulVec w)).re ≤ (lam - Δ) * normSq2 w) →
      0 < Δ → 0 < η → 0 < ε → ε ≤ η → 0 < δ →
      1 - δ ≤ (alg4 ch CM n Δ η ε δ).prob ρ
        (fun r y => 1 - ε ≤ Complex.normSq (braket ((alg4 ch CM n Δ η ε δ).output r y).toVec ψ)) := by sorry

end QuantumOnePCA369.PauliPCA
