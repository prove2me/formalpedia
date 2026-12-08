-- Prove2me | Theorems.hex_c0.hex_a7.Thm_MeloNoisyFermion_gaussSymm_dim
-- name    : MeloNoisyFermion.gaussSymm_dim
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:50.798617+00:00
-- url     : https://prove2.me/theorems/c0a70206-08a3-5d3a-9403-72371451b121
-- title:
--   The Gaussian-symmetric subspace: $P_\mu$ eigenprojectors of $\Lambda$, $\dim\ker\Lambda=\binom{2m}m<\binom{2^m+1}2=\dim\mathrm{Sym}^2$ (p. 8)
-- statement:
--   For every $m$:
--   1. the operators $c_i\otimes c_i$ ($i=1,\dots,2m$) commute pairwise;
--   2. for every $\mu\in\{\pm1\}^{2m}$, $P_\mu=2^{-2m}\prod_{i=1}^{2m}(I+\mu_ic_i\otimes c_i)$ is a rank-one orthogonal projector (Hermitian, idempotent, rank $1$) with $\Lambda P_\mu=(\sum_i\mu_i)P_\mu$;
--   3. the Gaussian-symmetric subspace $\ker\Lambda$ has dimension $\binom{2m}{m}$;
--   4. if $m\ge1$, then $\binom{2m}{m}<\binom{2^m+1}{2}$, and $\binom{2^m+1}{2}$ is the dimension of the symmetric subspace $\mathrm{Sym}^2(\mathbb C^{2^m})=\{v:Pv=v\}$, $P$ the SWAP.
--
--   Differences from the source:
--   - reading: "the projectors on the eigenstates are P_µ … with eigenvalue Σ µ_i of Λ. Hence the Gaussian-symmetric subspace is spanned by (2m choose m) orthogonal eigenvectors P_µ with Σ_i µ_i = 0" → each P_µ is Hermitian, idempotent, of rank 1, with Λ P_µ = (Σ µ_i) P_µ; and finrank (ker Λ) = C(2m, m); reason: the P_µ are rank-one projectors (each has trace 1), so the span statement is the dimension count; µ ranges over {±1}^{2m} encoded as real ±1
--   - encoding: Sym²(C^{2^m}), the vectors invariant under the SWAP operator P (p. 8) → ker (swapOp m − 1); reason: same subspace
--   - reading: "for any m ≥ 1" → the comparison clause is stated under 1 ≤ m; clauses 1–3 for every m; reason: at m = 0 both binomials equal 1; the paper restricts the comparison to m ≥ 1
--   - encoding: abstract Majorana operators c_1, ..., c_2m on the 2^m-dimensional Fock space (C_2m) → the Jordan–Wigner matrices FermiCap.Gaussian.majorana m (j − 1) on Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ (paper index j ↦ 0-based j − 1); reason: every Hermitian family with {c_j, c_k} = 2δ_jk I on ℂ^{2^m} is unitarily equivalent to this one (footnote ∥, p. 3), and every notion used (parity, Gaussian states, correlation matrix, Λ, trace norm, positivity) is invariant under that unitary; no instance is added or lost
--   - encoding: C_2m ⊗ C_2m and C_2m^{⊗n} (pp. 8–11) → ordinary Kronecker tensor products: two copies on Qubits m × Qubits m (⊗ₖ), n copies on Fin n → Qubits m (coordinate k = tensor factor k + 1); Λ = Σ_i c_i ⊗ c_i, Λ_{k,l} = Σ_i c_i^{(k)} c_i^{(l)}, Tr_{2,…,n} = ptraceKeep 0; reason: the paper's tensor products of the 2^m-dimensional spaces are ordinary (not graded) products; Λ ρ_ext = 0 is the operator product as printed
-- source:
--   de Melo, Ćwikliński, Terhal, The Power of Noisy Fermionic Quantum Computation, arXiv:1208.5334v3, Dimension of the Gaussian-symmetric subspace (p. 8), p. 8

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_66.hex_0d.Def_MeloNoisyFermion_Basic
import Definitions.hex_fd.hex_3f.Def_MeloNoisyFermion_Extension

open Matrix
open scoped ComplexOrder Kronecker

namespace MeloNoisyFermion

open FermiCap.Gaussian

/-- arXiv:1208.5334v3, p. 8: the operators `c_i ⊗ c_i` commute pairwise; for every
`mu ∈ {±1}^{2m}`, `P_mu = 2^{−2m} ∏_i (I + mu_i c_i ⊗ c_i)` is a rank-one orthogonal projector with
`Λ P_mu = (Σ_i mu_i) P_mu`; the Gaussian-symmetric subspace `ker Λ` has dimension `C(2m, m)`; and for
`m ≥ 1`, `C(2m, m) < C(2^m + 1, 2)`, the dimension of the symmetric subspace `Sym²`. -/
theorem gaussSymm_dim (m : ℕ) :
    (∀ i j : Fin (2 * m), (majorana m i ⊗ₖ majorana m i) * (majorana m j ⊗ₖ majorana m j) =
        (majorana m j ⊗ₖ majorana m j) * (majorana m i ⊗ₖ majorana m i)) ∧
      (∀ mu : Fin (2 * m) → ℝ, (∀ i, mu i = 1 ∨ mu i = -1) →
        let P : Matrix (Qubits m × Qubits m) (Qubits m × Qubits m) ℂ :=
          ((2 : ℂ) ^ (2 * m))⁻¹ • (List.ofFn fun i : Fin (2 * m) =>
            (1 + ((mu i : ℝ) : ℂ) • (majorana m i ⊗ₖ majorana m i))).prod
        P.IsHermitian ∧ P * P = P ∧ P.rank = 1 ∧ Lambda m * P = ((∑ i, mu i : ℝ) : ℂ) • P) ∧
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (Lambda m))) = Nat.choose (2 * m) m ∧
      (1 ≤ m → Nat.choose (2 * m) m < Nat.choose (2 ^ m + 1) 2 ∧
        Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (swapOp m - 1))) =
          Nat.choose (2 ^ m + 1) 2) := by sorry

end MeloNoisyFermion
