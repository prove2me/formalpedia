-- Prove2me | Theorems.hex_d3.hex_fa.Thm_QEntropyRemainder_example_2_8
-- name    : QEntropyRemainder.example_2_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:37.6412+00:00
-- url     : https://prove2.me/theorems/d3fa5679-9da9-5afb-88eb-4f937e00f1c5
-- title:
--   Example (Section 2.1, Eq. (2.8)) — the normalized antisymmetric projection saturates (2.1); $D=\ln\frac{2N}{N-1}$
-- statement:
--   For every $N\ge2$, on $\mathcal H\otimes\mathcal H$ with $\mathcal H=\mathbb C^N$, let $\rho=P_\wedge/\operatorname{Tr}P_\wedge$ be the normalized projection onto $\mathcal H\wedge\mathcal H$ and $\sigma=\operatorname{Tr}_2\rho\otimes\operatorname{Tr}_1\rho$. Then
--
--   - (a) $\operatorname{Tr}_2\rho=\operatorname{Tr}_1\rho=I/N$, so $\sigma=I/N^2$ is the normalized identity;
--   - (b) $D(\rho\|\sigma)=\ln\frac{2N}{N-1}$;
--   - (c) $-2\ln\operatorname{Tr}[\rho^{1/2}\sigma^{1/2}]=\ln\frac{2N}{N-1}$ ((b) and (c) are Eq. (2.8));
--   - (d) $\ln\frac{2N}{N-1}>\ln2$;
--   - (e) the two sides of (2.1) are equal for $\rho_{12}=\rho$: $S_1+S_2-S_{12}=-2\ln\big(1-\tfrac12\operatorname{Tr}[(\sqrt{\rho}-\sqrt{\rho_1\otimes\rho_2})^2]\big)$;
--   - (f) $\tfrac12(\operatorname{Tr}|\rho-\sigma|)^2=\tfrac12\big(\frac{N+1}{N}\big)^2$.
--
--   Moreover $\tfrac12(\operatorname{Tr}|\rho-\sigma|)^2\to\tfrac12$ as $N\to\infty$.
--
--   Differences from the source:
--   - reading: ρ is the two-particle reduced density matrix of the N-particle Slater determinant, 'which is the normalized projection onto H∧H' → ρ defined as P∧/Tr P∧ with P∧ = (I − SWAP)/2; reason: the paper identifies the two and computes with the normalized projection; the identification is asserted, not proved (inventory source_scope)
--   - reading: σ is the tensor product of the one-particle reduced density matrix with itself, 'so that σ is the normalized identity' → σ = Tr₂ρ ⊗ Tr₁ρ, and clause (a) proves Tr₂ρ = Tr₁ρ = I/N and σ = I/N²; reason: the one-particle reduced density matrix of the Slater state is the marginal of its two-particle one; proving σ = I/N² instead of assuming it
--   - encoding: N-dimensional H (N unrestricted) → N ≥ 2; reason: for N ≤ 1 the space H∧H is 0, ρ does not exist and 2N/(N−1) is undefined; only undefined cases are excluded
--   - reading: 'this shows that the two sides of inequality (2.1) are equal' (with (2.5)) → clause (e): S1 + S2 − S12 equals the right side of (2.1) for ρ12 = ρ; reason: the explicit equality the sentence asserts
--   - reading: 'which is approximately 0.5 for large N' → ½(Tr|ρ−σ|)² tends to ½ as N → ∞; reason: the precise content of 'approximately 0.5 for large N'
--   - encoding: Tr[ρ^{1/2}σ^{1/2}], Tr[(√ρ − √(ρ1⊗ρ2))²] (real numbers) → real parts of the complex matrix traces; reason: traces of products of two Hermitian matrices and of squares of Hermitian matrices are real; same values
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Example (Section 2.1, Eq. (2.8)), p. 3

import Mathlib
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace
import Definitions.hex_be.hex_d3.Def_QEntropyRemainder_SlaterExample

open scoped Matrix ComplexOrder Kronecker Topology

namespace QEntropyRemainder

/-- **Example (Section 2.1, Eq. (2.8))** (arXiv:1402.3840v2, p. 3). For every `N ≥ 2`, on
`H ⊗ H` with `H = ℂ^N`, let `ρ` be the normalized projection onto `H ∧ H` and
`σ = Tr₂ ρ ⊗ Tr₁ ρ`. Then
(a) `Tr₂ ρ = Tr₁ ρ = I/N`, so `σ = I/N²` is the normalized identity;
(b) `D(ρ‖σ) = ln(2N/(N−1))`;
(c) `−2 ln Tr[ρ^{1/2} σ^{1/2}] = ln(2N/(N−1))`   ((b), (c): Eq. (2.8));
(d) `ln(2N/(N−1)) > ln 2`;
(e) the two sides of (2.1) are equal for `ρ₁₂ = ρ`:
  `S₁ + S₂ − S₁₂ = −2 ln(1 − ½ Tr[(√ρ − √(ρ₁ ⊗ ρ₂))²])`;
(f) the right side of (2.7) is `½ (Tr|ρ − σ|)² = ½ ((N+1)/N)²`;
and this quantity tends to `½` as `N → ∞`. -/
theorem example_2_8 :
    (∀ N : ℕ, 2 ≤ N →
      (ptrace2 (slaterRho N) = ((N : ℂ)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ) ∧
        ptrace1 (slaterRho N) = ((N : ℂ)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ) ∧
        slaterSigma N = (((N : ℂ) ^ 2)⁻¹) • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)) ∧
      relEntropy (slaterRho N) (slaterSigma N) = Real.log (2 * N / ((N : ℝ) - 1)) ∧
      -2 * Real.log (msqrt (slaterRho N) * msqrt (slaterSigma N)).trace.re =
        Real.log (2 * N / ((N : ℝ) - 1)) ∧
      Real.log 2 < Real.log (2 * N / ((N : ℝ) - 1)) ∧
      vnEntropy (ptrace2 (slaterRho N)) + vnEntropy (ptrace1 (slaterRho N))
          - vnEntropy (slaterRho N) =
        -2 * Real.log (1 - (1 / 2 : ℝ) * ((msqrt (slaterRho N)
          - msqrt (ptrace2 (slaterRho N) ⊗ₖ ptrace1 (slaterRho N))) ^ 2).trace.re) ∧
      (1 / 2 : ℝ) * traceNorm (slaterRho N - slaterSigma N) ^ 2 =
        (1 / 2 : ℝ) * (((N : ℝ) + 1) / N) ^ 2) ∧
    Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) * traceNorm (slaterRho N - slaterSigma N) ^ 2)
      Filter.atTop (𝓝 (1 / 2 : ℝ)) := by sorry

end QEntropyRemainder
