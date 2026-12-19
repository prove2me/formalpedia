-- Prove2me | Theorems.hex_65.hex_bb.Thm_PlaceboDiscontinuity_lemma_E_1
-- name    : PlaceboDiscontinuity.lemma_E_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:46.719671+00:00
-- url     : https://prove2.me/theorems/65bb9f69-fcea-5777-9142-baa3b0dadd68
-- title:
--   Lemma E.1 — n⁻¹Q₋ →p f_{d,−}(d*)∫₀^∞K · lim Cov(Z, Wᵀ | D = d* − ε) (corrected: uniformly integrable design moments)
-- statement:
--   Lemma E.1 (p. 54). Under Assumptions 7a-c and 8, an i.i.d. sample, $h_n\to0$ and $nh_n\to\infty$: $n^{-1}Q_-\to_p\kappa\lim_{\epsilon\downarrow0}\mathrm{Cov}(Z_i,W_i^\top\mid D=d^*-\epsilon)$ with $\kappa=f_{d,-}(d^*)\int_0^\infty K(u)\,du$.
--
--   Differences from the source:
--   - reading: sampling scheme not stated → (D_i, Y_i, W_i, Z_i, A_i), i ∈ ℕ, are independent measurable copies with the design law; the estimator at n uses the first n; reason: the proofs use i.i.d. Chebyshev bounds and a Lyapunov CLT (Hahn et al. 2001; pp. 55, 66-69)
--   - reading: g_±, γ_± in Assumptions 7a-b without equation (1) → arbitrary functions g_± and vectors γ_± for which Assumptions 7a-b hold; reason: the statement does not assume equation (1); Assumption 7 mentions g_±, γ_±
--   - encoding: →p, o_p(1) for vectors and matrices → convergence in probability with outer probabilities, coordinatewise (entrywise); reason: equivalent to convergence in any norm in finite dimension; no measurability of estimators presupposed
--   - encoding: conditional means E[· | D = d] and their one-sided limits at d* used as defined quantities → hypotheses that Y, W_j, Z_j, Z_jW_k, Z_jY are integrable given D = d ∈ D(ε) and that the one-sided limits used (f_{d,±}(d*), means, Cov limits) exist; reason: the paper uses these objects as defined; the hypotheses only exclude undefined cases
--   - encoding: Assumption 8 (kernel symmetric, bounded, continuous at 0, bounded support) → the same, plus K measurable; reason: the kernel constants γ_{k,j} are integrals of K; a non-measurable K makes them undefined
--   - encoding: bandwidth h_n → h_n > 0 for every n; reason: a bandwidth is positive; only undefined cases excluded
--   - correction: Assumption 7 bounds the conditional means and the moments of the residuals ε_y, ε_{w_j}, Z_jε_y, but gives no tail condition on Z_j or Z_jW_k (and, without 7d, none on Y, W_j, Z_jY) → added premise DesignUI: the conditional laws of Y, W_j, Z_j, Z_jW_k and Z_jY given D = d are uniformly integrable for d ∈ D(ε); reason: the proofs control the kernel averages through these moments (Chebyshev, p. 55; "boundedness ... from Assumption 7", pp. 56, 85). Without a tail bound the printed result fails: with Z_jW_k = |t|^{-4} on an event of probability |t|^4 at D = d* + t (mean bounded and continuous, Z_jε_y = 0 there, Assumptions 1-5, 7, 8 and equation (1) intact) and h_n = c n^{-1/5}, a Poisson number of O(1) jumps enters n⁻¹Σω_{i,+}Z_iW_iᵀ, so the design matrices do not converge in probability (DISPROOF.md §7)
-- source:
--   arXiv:2507.12693v2, Lemma E.1, p. 54

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

/-- Lemma E.1 (`Q₋`-limit, p. 54). Under Assumptions 7a-c and 8, with `h → 0` and `nh → ∞`,
`n⁻¹ Q₋ →p κ lim_{ε↓0} Cov(Z_i, W_iᵀ | D = d* − ε)` with `κ = f_{d,−}(d*) ∫_0^∞ K(u) du`. The conditional laws of `Y`, `W_j`, `Z_j`, `Z_jW_k`, `Z_jY` given `D = d` are assumed
uniformly integrable on `D(ε)` (correction, DISPROOF.md §7). -/
theorem lemma_E_1 {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} (O : Design q) (P : Measure Ω)
    (X : ℕ → Ω → Obs q) (hX : IsIIDSample P X O) (ε : ℝ) (hε : 0 < ε) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (h7a : O.Assumption7a ε g) (h7b : O.Assumption7b ε g γ)
    (h7c : O.Assumption7c ε) (K : ℝ → ℝ) (h8 : Assumption8 K) (hn : ℕ → ℝ)
    (hpos : ∀ n, 0 < hn n) (hh0 : Tendsto hn atTop (𝓝 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop) (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε)
    (hlim : HasSideLim Side.minus (fun t => O.fD (O.dstar + t)) ∧
      (∀ j, HasSideLim Side.minus (O.muW j)) ∧ (∀ j, HasSideLim Side.minus (O.muZ j)) ∧
      ∀ j k, HasSideLim Side.minus (O.muZW j k)) :
    ConvInProbMat P (fun n ω => (⟨K, O.dstar, hn n, hn n⟩ : Tuning).QminusAvg (path X ω) n)
      ((O.fSide Side.minus * ∫ u in Ioi (0 : ℝ), K u) • O.covZW Side.minus) := by sorry

end PlaceboDiscontinuity
