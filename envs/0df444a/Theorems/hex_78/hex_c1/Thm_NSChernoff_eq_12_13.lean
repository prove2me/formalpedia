-- Prove2me | Theorems.hex_78.hex_c1.Thm_NSChernoff_eq_12_13
-- name    : NSChernoff.eq_12_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:10.966383+00:00
-- url     : https://prove2.me/theorems/78c1ac7d-1ece-51d3-9333-173fc2efbb50
-- title:
--   Section 3, Eqs. (10), (12)-(13) — Err(Π) ≥ ¼Σ min{λ_i,γ_j}|⟨x_i|y_j⟩|² = ¼Σ min{p_ij,q_ij}, with ½Σ min{p_ij,q_ij} = Δ(P,Q)
-- statement:
--   Let $\rho_0=\sum_i\lambda_i|x_i\rangle\langle x_i|$ and $\rho_1=\sum_j\gamma_j|y_j\rangle\langle y_j|$ be density matrices on $\mathbb C^d$ with any orthonormal eigenbases $(x_i)$, $(y_j)$, and let $\Pi$ be any orthogonal projection. With $p_{i,j}=\lambda_i|\langle x_i|y_j\rangle|^2$ and $q_{i,j}=\gamma_j|\langle x_i|y_j\rangle|^2$ as in (11):
--
--   (10) $\mathrm{Err}(\Pi)\ge\sum_{i,j}\tfrac14\min\{\lambda_i,\gamma_j\}|\langle x_i|y_j\rangle|^2$;
--
--   (12) this sum equals $\tfrac14\sum_{i,j}\min\{p_{i,j},q_{i,j}\}$;
--
--   (11) $(p_{i,j})$ and $(q_{i,j})$ are probability distributions on the $d^2$ index pairs;
--
--   (13) $\tfrac12\sum_{i,j}\min\{p_{i,j},q_{i,j}\}=\Delta(P,Q)$, the classical minimal Bayesian error (6).
--
--   Differences from the source:
--   - encoding: H = C^d, B(H^{⊗n}) the d^n × d^n complex matrices, ρ^{⊗n} the n-fold Kronecker power → Matrix ι ι ℂ for an arbitrary finite index type ι; operators on H^{⊗n} are matrices indexed by Fin n → ι, with ρ^{⊗n}(f, g) = ∏_k ρ(f k, g k); reason: every d-dimensional complex Hilbert space is unitarily ℂ^ι with |ι| = d, and (Fin n → ι) indexes the product basis of H^{⊗n}; same instances
--   - encoding: density matrix: complex self-adjoint positive (nonnegative definite) matrix with trace 1 → IsDensityMatrix: Matrix.PosSemidef and trace = 1; reason: PosSemidef includes self-adjointness; same instances
--   - encoding: spectral representations ρ0 = Σ λ_i |x_i⟩⟨x_i|, ρ1 = Σ γ_j |y_j⟩⟨y_j| with orthonormal eigenbases → x, y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) and real ev0, ev1 with ρ0 = Σ ev0_i |x_i⟩⟨x_i|, ρ1 = Σ ev1_j |y_j⟩⟨y_j| (IsSpectralDecomp), every choice allowed; reason: this is the paper's spectral representation over an arbitrary ONB of eigenvectors; the statement quantifies over all choices; same instances
--   - encoding: test projection / projection Π → IsTestProjection: Hermitian and idempotent matrix (orthogonal projection); reason: the paper's projections are orthogonal projections onto subspaces (p. 8); same instances
--   - encoding: Err(Π) = ½ Tr[Π ρ0 + (1 − Π) ρ1] → qErr = ½ · Re Tr[Π σ0 + (1 − Π) σ1]; reason: the trace is real for Hermitian Π and Hermitian σ_i; same values
--   - encoding: Δ(P,Q) for probability measures P, Q on d² elements → discreteBayesErr p q: Δ of (6) for Σ p(x)δ_x and Σ q(x)δ_x on ι × ι with all subsets measurable, in [0,∞]; the left side as ENNReal.ofReal; reason: a finite set carries the discrete σ-algebra; p, q ≥ 0 by clause (11); same values
--   - encoding: P, Q define probability measures → the weights are nonnegative and sum to 1; reason: a probability measure on a finite set is exactly such a weight function; same content
-- source:
--   arXiv:quant-ph/0607216v2, Section 3, Eqs. (10), (12)-(13) (p. 9)

import Mathlib
import Definitions.hex_56.hex_dc.Def_NSChernoff_Quantum

open MeasureTheory
open scoped ENNReal

/-!
Section 3, Eqs. (10), (11)–(13), p. 9, of M. Nussbaum and A. Szkoła, arXiv:quant-ph/0607216v2: the
quantum error of any projection is bounded below by the Nussbaum–Szkoła weights, which are
probability distributions on `d²` elements whose classical minimal Bayesian error is
`½ Σ min{p_{i,j}, q_{i,j}}`. Stated for every choice of orthonormal eigenbases.
-/

namespace NSChernoff

/-- Section 3, (10)–(13): for density matrices `ρ0 = Σ λ_i |x_i⟩⟨x_i|`, `ρ1 = Σ γ_j |y_j⟩⟨y_j|` (any
orthonormal eigenbases `x, y`) and every orthogonal projection `Π`,
(10) `Err(Π) ≥ Σ_{i,j} ¼ min{λ_i, γ_j} |⟨x_i|y_j⟩|²`;
(12) this sum equals `¼ Σ_{i,j} min{p_{i,j}, q_{i,j}}`;
(11) `p` and `q` are probability distributions on `ι × ι`;
(13) `½ Σ_{i,j} min{p_{i,j}, q_{i,j}} = Δ(P, Q)`. -/
theorem eq_12_13 {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ0 ρ1 : Matrix ι ι ℂ)
    (h0 : IsDensityMatrix ρ0) (h1 : IsDensityMatrix ρ1)
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (ev0 ev1 : ι → ℝ)
    (hx : IsSpectralDecomp ρ0 x ev0) (hy : IsSpectralDecomp ρ1 y ev1)
    (r : Matrix ι ι ℂ) (hr : IsTestProjection r) :
    (∑ i, ∑ j, (1 / 4 : ℝ) * min (ev0 i) (ev1 j) * overlap x y i j ≤ qErr ρ0 ρ1 r) ∧
    (∑ i, ∑ j, (1 / 4 : ℝ) * min (ev0 i) (ev1 j) * overlap x y i j =
      (1 / 4 : ℝ) * ∑ ij : ι × ι, min (nsP ev0 x y ij) (nsQ ev1 x y ij)) ∧
    ((∀ ij, 0 ≤ nsP ev0 x y ij) ∧ ∑ ij : ι × ι, nsP ev0 x y ij = 1) ∧
    ((∀ ij, 0 ≤ nsQ ev1 x y ij) ∧ ∑ ij : ι × ι, nsQ ev1 x y ij = 1) ∧
    ENNReal.ofReal ((1 / 2 : ℝ) * ∑ ij : ι × ι, min (nsP ev0 x y ij) (nsQ ev1 x y ij)) =
      discreteBayesErr (nsP ev0 x y) (nsQ ev1 x y) := by sorry

end NSChernoff
