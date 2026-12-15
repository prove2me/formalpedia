-- Prove2me | Theorems.hex_a4.hex_75.Thm_NSChernoff_ns_trace_identity
-- name    : NSChernoff.ns_trace_identity
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:14.393113+00:00
-- url     : https://prove2.me/theorems/a4755767-79be-5414-b9ab-5e0174159948
-- title:
--   Section 3, final identity — Σ p_ij^{1−s} q_ij^s = Σ λ_i^{1−s}γ_j^s|⟨x_i|y_j⟩|² = Tr[ρ0^{1−s}ρ1^s]
-- statement:
--   Let $\rho_0=\sum_i\lambda_i|x_i\rangle\langle x_i|$ and $\rho_1=\sum_j\gamma_j|y_j\rangle\langle y_j|$ be density matrices on $\mathbb C^d$ with any orthonormal eigenbases, and $p_{i,j},q_{i,j}$ as in (11). For every $s\in[0,1]$,
--   $$\sum_{i,j}p_{i,j}^{1-s}q_{i,j}^s=\sum_{i,j}\lambda_i^{1-s}\gamma_j^s|\langle x_i|y_j\rangle|^2=\operatorname{Tr}[\rho_0^{1-s}\rho_1^s].$$
--
--   Differences from the source:
--   - encoding: H = C^d, B(H^{⊗n}) the d^n × d^n complex matrices, ρ^{⊗n} the n-fold Kronecker power → Matrix ι ι ℂ for an arbitrary finite index type ι; operators on H^{⊗n} are matrices indexed by Fin n → ι, with ρ^{⊗n}(f, g) = ∏_k ρ(f k, g k); reason: every d-dimensional complex Hilbert space is unitarily ℂ^ι with |ι| = d, and (Fin n → ι) indexes the product basis of H^{⊗n}; same instances
--   - encoding: density matrix: complex self-adjoint positive (nonnegative definite) matrix with trace 1 → IsDensityMatrix: Matrix.PosSemidef and trace = 1; reason: PosSemidef includes self-adjointness; same instances
--   - encoding: spectral representations ρ0 = Σ λ_i |x_i⟩⟨x_i|, ρ1 = Σ γ_j |y_j⟩⟨y_j| with orthonormal eigenbases → x, y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) and real ev0, ev1 with ρ0 = Σ ev0_i |x_i⟩⟨x_i|, ρ1 = Σ ev1_j |y_j⟩⟨y_j| (IsSpectralDecomp), every choice allowed; reason: this is the paper's spectral representation over an arbitrary ONB of eigenvectors; the statement quantifies over all choices; same instances
--   - reading: real powers p^{1−s}, λ^{1−s}, γ^s and matrix powers ρ^{1−s}, ρ^s at s ∈ [0,1], including s = 0, 1 → Real.rpow (0^0 = 1) and the functional-calculus power (ρ^0 = 1); reason: the paper fixes no convention at the endpoints; with 0^0 = 1 on both sides each equality holds for every s ∈ [0,1], as with the support convention applied consistently
--   - encoding: Tr[ρ0^{1−s} ρ1^s] → Re Tr[ρ0^{1−s} ρ1^s] (chernoffTrace); reason: the trace of a product of two positive semidefinite matrices is real; same values
-- source:
--   arXiv:quant-ph/0607216v2, Section 3, final identity (p. 10)

import Mathlib
import Definitions.hex_56.hex_dc.Def_NSChernoff_Quantum

/-!
Section 3, final identity, p. 10, of M. Nussbaum and A. Szkoła, arXiv:quant-ph/0607216v2: the
classical Chernoff target of the Nussbaum–Szkoła pair equals `Tr[ρ0^{1−s} ρ1^s]`. Powers of reals
are `Real.rpow` (`0 ^ 0 = 1`) and `ρ^t` is the functional-calculus power (`ρ^0 = 1`).
-/

namespace NSChernoff

/-- Section 3, final identity: for density matrices `ρ0 = Σ λ_i |x_i⟩⟨x_i|`, `ρ1 = Σ γ_j |y_j⟩⟨y_j|`
(any orthonormal eigenbases) and every `s ∈ [0, 1]`,
`Σ_{i,j} p_{i,j}^{1−s} q_{i,j}^s = Σ_{i,j} λ_i^{1−s} γ_j^s |⟨x_i|y_j⟩|² = Tr[ρ0^{1−s} ρ1^s]`. -/
theorem ns_trace_identity {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ0 ρ1 : Matrix ι ι ℂ)
    (h0 : IsDensityMatrix ρ0) (h1 : IsDensityMatrix ρ1)
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (ev0 ev1 : ι → ℝ)
    (hx : IsSpectralDecomp ρ0 x ev0) (hy : IsSpectralDecomp ρ1 y ev1)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (∑ ij : ι × ι, nsP ev0 x y ij ^ (1 - s) * nsQ ev1 x y ij ^ s =
      ∑ i, ∑ j, ev0 i ^ (1 - s) * ev1 j ^ s * overlap x y i j) ∧
    (∑ i, ∑ j, ev0 i ^ (1 - s) * ev1 j ^ s * overlap x y i j = chernoffTrace ρ0 ρ1 s) := by sorry

end NSChernoff
