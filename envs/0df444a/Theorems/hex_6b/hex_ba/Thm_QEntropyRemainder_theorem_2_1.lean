-- Prove2me | Theorems.hex_6b.hex_ba.Thm_QEntropyRemainder_theorem_2_1
-- name    : QEntropyRemainder.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:12.62705+00:00
-- url     : https://prove2.me/theorems/6bba1b22-cc8b-58e3-b2f3-65c807dcb7c3
-- title:
--   Theorem 2.1 (Quantitative subadditivity) — $S_1+S_2-S_{12}\ge-2\ln(1-\tfrac12\operatorname{Tr}[\sqrt{\rho_{12}}-\sqrt{\rho_1\otimes\rho_2}]^2)$, equality case, and the $N$-party bound (2.2)
-- statement:
--   Let $S(\rho)=-\operatorname{Tr}\rho\ln\rho$ (natural logarithm, $0\ln0=0$).
--
--   1. For every density matrix $\rho_{12}$ on $\mathcal H_1\otimes\mathcal H_2$, with $\rho_1=\operatorname{Tr}_2\rho_{12}$, $\rho_2=\operatorname{Tr}_1\rho_{12}$,
--   $$S_1+S_2-S_{12}\ \ge\ -2\ln\Big(1-\tfrac12\operatorname{Tr}\big[(\sqrt{\rho_{12}}-\sqrt{\rho_1\otimes\rho_2})^2\big]\Big).\qquad(2.1)$$
--   2. $S_1+S_2-S_{12}\ge0$, and $S_1+S_2-S_{12}=0$ if and only if $\rho_{12}=\rho_1\otimes\rho_2$.
--   3. For every $N$ and every density matrix $\rho$ on $\mathcal H_1\otimes\cdots\otimes\mathcal H_N$ with one-party marginals $\rho_1,\dots,\rho_N$ and $S_j=S(\rho_j)$,
--   $$\sum_{j=1}^NS_j-S(\rho)\ \ge\ -2\ln\Big(1-\tfrac12\operatorname{Tr}\big[(\sqrt{\rho}-\sqrt{\rho_1\otimes\cdots\otimes\rho_N})^2\big]\Big).\qquad(2.2)$$
--
--   The spaces are arbitrary finite-dimensional spaces and no invertibility of any density matrix is assumed.
--
--   Differences from the source:
--   - reading: density matrices on Hilbert spaces H1, H2, … (dimension not stated) → matrices over finite index types (finite-dimensional spaces); reason: the paper works with density matrices, matrix logarithms and Golden–Thompson throughout and its Example is N-dimensional; it states no trace-class or finite-entropy hypothesis that an infinite-dimensional reading would need
--   - generalization: ρ1···N on H1⊗···⊗HN (N ≥ 1 implicit) → every N : ℕ, including N = 0; reason: for N = 0 the space is one-dimensional, ρ = 1 and both sides of (2.2) are 0; every N ≥ 1 is the paper's claim
--   - reading: ρ1⊗···⊗ρN 'with an obvious notation' → ρj = trace over every party except j; ⊗ the entrywise N-fold product; reason: the standard meaning of the one-party marginals and their product
--   - encoding: Tr[A − B]² (trace of the square of a Hermitian matrix) → real part of trace((A − B)^2); reason: the trace is real; same value
--   - encoding: parties 1, …, N → parties indexed by Fin N (0, …, N−1); reason: index base only
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Theorem 2.1, p. 2

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker

namespace QEntropyRemainder

open QAlgorithms (IsDensityMatrix)

/-- **Theorem 2.1 (Quantitative subadditivity)** (arXiv:1402.3840v2, p. 2), all three clauses.
For finite index types `ι`, `κ` (the spaces `H₁`, `H₂`) and, for every `N`, finite index types
`ιs j` (`H₁, …, H_N`), with `S(ρ) = −Tr ρ ln ρ` (natural logarithm, `0 ln 0 = 0`):
(i) for every density matrix `ρ₁₂` on `H₁ ⊗ H₂`, with `ρ₁ = Tr₂ ρ₁₂`, `ρ₂ = Tr₁ ρ₁₂`,
  `S₁ + S₂ − S₁₂ ≥ −2 ln(1 − ½ Tr[(√ρ₁₂ − √(ρ₁ ⊗ ρ₂))²])`   (2.1);
(ii) `S₁ + S₂ − S₁₂ ≥ 0`, with equality iff `ρ₁₂ = ρ₁ ⊗ ρ₂`;
(iii) for every density matrix `ρ` on `H₁ ⊗ ⋯ ⊗ H_N` with one-party marginals `ρ_j`,
  `Σ_j S(ρ_j) − S(ρ) ≥ −2 ln(1 − ½ Tr[(√ρ − √(ρ₁ ⊗ ⋯ ⊗ ρ_N))²])`   (2.2).
No invertibility is assumed. -/
theorem theorem_2_1 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {N : ℕ} {ιs : Fin N → Type*} [∀ j, Fintype (ιs j)] [∀ j, DecidableEq (ιs j)] :
    (∀ ρ : Matrix (ι × κ) (ι × κ) ℂ, IsDensityMatrix ρ →
      vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ ≥
        -2 * Real.log (1 - (1 / 2 : ℝ) *
          ((msqrt ρ - msqrt (ptrace2 ρ ⊗ₖ ptrace1 ρ)) ^ 2).trace.re)) ∧
    (∀ ρ : Matrix (ι × κ) (ι × κ) ℂ, IsDensityMatrix ρ →
      0 ≤ vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ ∧
      (vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ = 0 ↔
        ρ = ptrace2 ρ ⊗ₖ ptrace1 ρ)) ∧
    (∀ ρ : Matrix ((j : Fin N) → ιs j) ((j : Fin N) → ιs j) ℂ, IsDensityMatrix ρ →
      ∑ j, vnEntropy (marginal ρ j) - vnEntropy ρ ≥
        -2 * Real.log (1 - (1 / 2 : ℝ) *
          ((msqrt ρ - msqrt (prodState (marginal ρ))) ^ 2).trace.re)) := by sorry

end QEntropyRemainder
