-- Prove2me | Theorems.hex_a3.hex_74.Thm_ThermalShadow_theorem_2
-- name    : ThermalShadow.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:54.177593+00:00
-- url     : https://prove2.me/theorems/a374f2c6-4d17-586e-a848-45dda99d7709
-- title:
--   Theorem 2 — $\Omega(\log(M/\delta)/\varepsilon^2)$ Gibbs samples are necessary for classical $\{0,1\}$-Hamiltonians, even with $2^{n/3}$ phase-oracle queries
-- statement:
--   There are absolute constants $c_1,c_2,C>0$ such that for all $\varepsilon,\delta\in(0,\tfrac1{10})$ and $M\ge1$ there are:
--   * a number of qubits $n\ge c_1\log(\log(M+1)/(\varepsilon\delta))$;
--   * $M$ Hermitian $n$-qubit observables $O_i$ with $\|O_i\|\le1$;
--   * an inverse temperature $0\le\beta\le Cn$;
--   * a nonempty family $\mathcal H$ of classical Hamiltonians (diagonal, $H_{jj}=f(j)\in\{0,1\}$).
--
--   Consider any algorithm that receives $S$ Gibbs samples of $H\in\mathcal H$ and makes $T\le2^{n/3}$ controlled queries to the phase oracle $|j\rangle\mapsto(-1)^{H_{jj}}|j\rangle$, with any finite workspace. Suppose that for every $H\in\mathcal H$ it estimates all $\operatorname{Tr}[\rho_\beta O_i]$ within $\varepsilon$ with probability at least $1-\delta$. Then $S\ge c_2\log(M/\delta)/\varepsilon^2$.
--
--   Differences from the source:
--   - reading: n = Ω(log(log(M+1)/(εδ))), β = O(n), Ω(log(M/δ)/ε²) → absolute constants c₁, c₂, C quantified before ε, δ, M; n existential with n ≥ c₁ log(log(M+1)/(εδ)); 0 ≤ β ≤ C n; S ≥ c₂ log(M/δ)/ε²; reason: Ω/O as uniform constants
--   - reading: an algorithm using Gibbs samples and 2^{n/3} (controlled) quantum queries → an algorithm that receives the S samples (copies of the diagonal ρ_β measured in the computational basis) and then makes T ≤ 2^{n/3} controlled phase queries with sample-dependent unitaries, any finite workspace, a final computational-basis measurement and classical post-processing; reason: the proof (p. 24) assumes WLOG that the samples come first; a copy of a diagonal state is a classical mixture of basis states; at most T queries is padded to exactly T with control-off queries
--   - encoding: classical Hamiltonians H ∈ {0,1}^{2^n×2^n} → diagonal matrices with H_jj = f(j) ∈ {0,1}, f : (Fin n → Bool) → Bool; reason: classical means diagonal (Appendix B)
-- source:
--   Chen, Gilyén, Efficiently estimating quantum thermal properties from exponentially fewer samples, arXiv:2603.16845v2, Theorem 2, p. 6

import Mathlib
import Definitions.hex_24.hex_61.Def_ThermalShadow_PhaseQuery

/-!
# Theorem 2 — `Ω(log(M/δ)/ε²)` Gibbs samples are necessary, even with `2^{n/3}` phase queries

Chen, Gilyén, arXiv:2603.16845v2, Theorem 2, p. 6 (restated p. 22, proof pp. 23–24).

**Constants.** There are absolute constants `c₁, c₂, C > 0`, fixed before every parameter.

**Construction.** For all `ε, δ ∈ (0, 1/10)` and `M ≥ 1` there are
* a number of qubits `n ≥ c₁ log(log(M+1)/(εδ))` (`n = Ω(log(log(M+1)/(εδ)))`),
* `M` Hermitian `n`-qubit observables `O_i` with `‖O_i‖ ≤ 1`,
* an inverse temperature `0 ≤ β ≤ C n` (`β = O(n)`), and
* a nonempty family `𝓗` of classical Hamiltonians, each diagonal with `{0,1}` diagonal
  `H_{jj} = f(j)`.

**Conclusion.** Consider any algorithm that
* receives `S` Gibbs samples of `H ∈ 𝓗`, and
* makes `T ≤ 2^{n/3}` controlled queries to the phase oracle `|j⟩ ↦ (−1)^{H_{jj}}|j⟩`, with any
  finite workspace.

Suppose that, for every `H ∈ 𝓗` (worst case), it estimates all `Tr[ρ_β O_i]` within `ε` with
success probability at least `1 − δ`. Then `S ≥ c₂ log(M/δ)/ε²`.
-/

namespace ThermalShadow

open Matrix

/-- **Theorem 2** (arXiv:2603.16845v2, p. 6). -/
theorem theorem_2 :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
    ∀ (ε δ : ℝ) (M : ℕ), 0 < ε → ε < 1 / 10 → 0 < δ → δ < 1 / 10 → 1 ≤ M →
    ∃ n : ℕ, c₁ * Real.log (Real.log ((M : ℝ) + 1) / (ε * δ)) ≤ n ∧
    ∃ O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      (∀ i, (O i).IsHermitian ∧ opNorm (O i) ≤ 1) ∧
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ C * n ∧
    ∃ 𝓗 : Set ((Fin n → Bool) → Bool), 𝓗.Nonempty ∧
    ∀ (S T : ℕ) (W : Type) [Fintype W] [DecidableEq W] (alg : SampleQueryAlg n M S T W),
      (T : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) →
      (∀ f ∈ 𝓗, 1 - δ ≤ sqSuccess alg β O f ε) →
      c₂ * Real.log (M / δ) / ε ^ 2 ≤ S := by sorry

end ThermalShadow
