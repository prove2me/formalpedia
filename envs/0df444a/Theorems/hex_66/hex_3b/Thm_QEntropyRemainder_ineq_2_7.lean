-- Prove2me | Theorems.hex_66.hex_3b.Thm_QEntropyRemainder_ineq_2_7
-- name    : QEntropyRemainder.ineq_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:01.268815+00:00
-- url     : https://prove2.me/theorems/663b2af9-34fb-5ec0-9549-fae5f55e94fe
-- title:
--   Inequality (2.7) — $S_1+S_2-S_{12}\ge\tfrac12(\operatorname{Tr}|\rho_{12}-\rho_1\otimes\rho_2|)^2$, equality only at zero mutual information
-- statement:
--   For every density matrix $\rho_{12}$ on $\mathcal H_1\otimes\mathcal H_2$, with $\rho_1=\operatorname{Tr}_2\rho_{12}$, $\rho_2=\operatorname{Tr}_1\rho_{12}$:
--
--   1. $S_1+S_2-S_{12}\ \ge\ \tfrac12\big(\operatorname{Tr}|\rho_{12}-\rho_1\otimes\rho_2|\big)^2$, where $\operatorname{Tr}|X|$ is the trace norm;
--   2. if equality holds in 1, then $S_1+S_2-S_{12}=0$.
--
--   Differences from the source:
--   - reading: density matrices on Hilbert spaces H1, H2, … (dimension not stated) → matrices over finite index types (finite-dimensional spaces); reason: the paper works with density matrices, matrix logarithms and Golden–Thompson throughout and its Example is N-dimensional; it states no trace-class or finite-entropy hypothesis that an infinite-dimensional reading would need
--   - encoding: Tr|X| → Tr √(X†X) (real part); reason: for the Hermitian X = ρ12 − ρ1⊗ρ2 this is the sum of the absolute values of the eigenvalues; same value
--   - reading: there is equality in (2.7) only when the mutual information is zero → equality in (2.7) implies S1 + S2 − S12 = 0; reason: literal reading of 'only when'
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Inequality (2.7), p. 3

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker

namespace QEntropyRemainder

open QAlgorithms (IsDensityMatrix)

/-- **Inequality (2.7)** with its equality remark (arXiv:1402.3840v2, p. 3). For every density
matrix `ρ₁₂` on `H₁ ⊗ H₂`, with `ρ₁ = Tr₂ ρ₁₂`, `ρ₂ = Tr₁ ρ₁₂` and `Tr|X|` the trace norm:
(i) `S₁ + S₂ − S₁₂ ≥ ½ (Tr|ρ₁₂ − ρ₁ ⊗ ρ₂|)²`;
(ii) there is equality in (i) only when the mutual information `S₁ + S₂ − S₁₂` is zero. -/
theorem ineq_2_7 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : IsDensityMatrix ρ) :
    vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ ≥
        (1 / 2 : ℝ) * traceNorm (ρ - ptrace2 ρ ⊗ₖ ptrace1 ρ) ^ 2 ∧
      (vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ =
          (1 / 2 : ℝ) * traceNorm (ρ - ptrace2 ρ ⊗ₖ ptrace1 ρ) ^ 2 →
        vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ = 0) := by sorry

end QEntropyRemainder
