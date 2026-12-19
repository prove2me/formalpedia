-- Prove2me | Theorems.hex_a7.hex_7a.Thm_PlaceboDiscontinuity_proposition_2
-- name    : PlaceboDiscontinuity.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:53.486555+00:00
-- url     : https://prove2.me/theorems/a77a67c2-8c9a-55b6-93e7-30179a87b899
-- title:
--   Proposition 2 — probability limit of τ̂_pdd and the local-projection characterization of γ₋ (corrected: invertible limit matrices, uniformly integrable design moments)
-- statement:
--   Proposition 2 (pp. 26-27). Under Assumptions 7a-c and 8, an i.i.d. sample, $nh_n\to\infty$, $h_n\to0$, and invertible $\Gamma_{\pm,1}$, $\Psi_{\pm,1}$: $\hat\tau_{pdd}\to_p\tau^y_{rdd}-(\tau^w_{rdd})^\top\gamma_-$ with $\gamma_-=\lim_{\epsilon\downarrow0}\mathrm{Cov}(Z_i,W_i^\top\mid D=d^*-\epsilon)^{-1}\mathrm{Cov}(Z_i,Y_i\mid D=d^*-\epsilon)$; and $\gamma_-$ solves the local projection problem: for some $c$, $\eta=Y-c-W^\top\gamma_-$ satisfies $\lim_{\epsilon\downarrow0}E[\eta Z_i\mid D_i=d^*-\epsilon]=0$ and $\lim_{\epsilon\downarrow0}E[\eta\mid D_i=d^*-\epsilon]=0$.
--
--   Differences from the source:
--   - reading: sampling scheme not stated → (D_i, Y_i, W_i, Z_i, A_i), i ∈ ℕ, are independent measurable copies with the design law; the estimator at n uses the first n; reason: the proofs use i.i.d. Chebyshev bounds and a Lyapunov CLT (Hahn et al. 2001; pp. 55, 66-69)
--   - reading: g_±, γ_± in Assumptions 7a-b without equation (1) → arbitrary functions g_± and vectors γ_± for which Assumptions 7a-b hold; reason: the statement does not assume equation (1); Assumption 7 mentions g_±, γ_±
--   - encoding: →p, o_p(1) for vectors and matrices → convergence in probability with outer probabilities, coordinatewise (entrywise); reason: equivalent to convergence in any norm in finite dimension; no measurability of estimators presupposed
--   - encoding: conditional means E[· | D = d] and their one-sided limits at d* used as defined quantities → hypotheses that Y, W_j, Z_j, Z_jW_k, Z_jY are integrable given D = d ∈ D(ε) and that the one-sided limits used (f_{d,±}(d*), means, Cov limits) exist; reason: the paper uses these objects as defined; the hypotheses only exclude undefined cases
--   - encoding: Assumption 8 (kernel symmetric, bounded, continuous at 0, bounded support) → the same, plus K measurable; reason: the kernel constants γ_{k,j} are integrals of K; a non-measurable K makes them undefined
--   - encoding: bandwidth h_n → h_n > 0 for every n; reason: a bandwidth is positive; only undefined cases excluded
--   - correction: invertibility of the limit matrices presupposed (inverses in the statement) → added premise: Γ_{±,1} and Ψ_{±,1} (hence lim Cov(Z, Wᵀ | D = d* ∓ ε)) invertible; reason: Lean inverts singular matrices to 0; if a limit matrix is singular (degenerate kernel, f_{d,±}(d*) = 0, or a weak proxy with singular lim Cov(Z, Wᵀ | D), p. 24) the estimators do not converge to the stated limits
--   - reading: "Y = c + Wᵀγ₋ + η" with the two limit conditions → there is a constant c for which η = Y − c − Wᵀγ₋ satisfies both limit conditions; reason: the intercept c is not specified in the source
--   - correction: Assumption 7 bounds the conditional means and the moments of the residuals ε_y, ε_{w_j}, Z_jε_y, but gives no tail condition on Z_j or Z_jW_k (and, without 7d, none on Y, W_j, Z_jY) → added premise DesignUI: the conditional laws of Y, W_j, Z_j, Z_jW_k and Z_jY given D = d are uniformly integrable for d ∈ D(ε); reason: the proofs control the kernel averages through these moments (Chebyshev, p. 55; "boundedness ... from Assumption 7", pp. 56, 85). Without a tail bound the printed result fails: with Z_jW_k = |t|^{-4} on an event of probability |t|^4 at D = d* + t (mean bounded and continuous, Z_jε_y = 0 there, Assumptions 1-5, 7, 8 and equation (1) intact) and h_n = c n^{-1/5}, a Poisson number of O(1) jumps enters n⁻¹Σω_{i,+}Z_iW_iᵀ, so the design matrices do not converge in probability (DISPROOF.md §7)
-- source:
--   arXiv:2507.12693v2, Proposition 2, p. 26

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

/-- Proposition 2 (probability limit, pp. 26-27). Under Assumptions 7a-c and 8, with `nh_n → ∞`
and `h_n → 0` (and the limit matrices `Γ_{±,1}`, `Ψ_{±,1}` invertible),
`τ̂_pdd →p τ^y_rdd − (τ^w_rdd)ᵀγ_−` with
`γ_− = lim_{ε↓0} Cov(Z_i, W_iᵀ | D = d* − ε)⁻¹ Cov(Z_i, Y_i | D = d* − ε)`, and `γ_−` solves the local
projection problem: for some `c`, `η = Y − c − Wᵀγ_−` has `lim_{ε↓0} E[ηZ_i | D_i = d* − ε] = 0` and
`lim_{ε↓0} E[η | D_i = d* − ε] = 0`. The conditional laws of `Y`, `W_j`, `Z_j`, `Z_jW_k`, `Z_jY` given `D = d` are assumed
uniformly integrable on `D(ε)` (correction, DISPROOF.md §7). -/
theorem proposition_2 {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (O : Design q) (P : Measure Ω)
    (X : ℕ → Ω → Obs q) (hX : IsIIDSample P X O) (ε : ℝ) (hε : 0 < ε) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (h7a : O.Assumption7a ε g) (h7b : O.Assumption7b ε g γ)
    (h7c : O.Assumption7c ε) (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Tendsto hn atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε) (hlim : O.MeanLimits)
    (hinv : ∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det) :
    ConvInProb P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).tauHatPdd (path X ω) n)
      (O.tauYRdd - O.tauWRdd ⬝ᵥ O.gammaMinusLim) ∧
    ∃ c : ℝ,
      (∀ j, Tendsto (fun t => O.condE (fun y => (y.1 - c - y.2.1 ⬝ᵥ O.gammaMinusLim) * y.2.2.1 j)
        (O.dstar + t)) (𝓝[<] 0) (𝓝 0)) ∧
      Tendsto (fun t => O.condE (fun y => y.1 - c - y.2.1 ⬝ᵥ O.gammaMinusLim) (O.dstar + t))
        (𝓝[<] 0) (𝓝 0) := by sorry

end PlaceboDiscontinuity
