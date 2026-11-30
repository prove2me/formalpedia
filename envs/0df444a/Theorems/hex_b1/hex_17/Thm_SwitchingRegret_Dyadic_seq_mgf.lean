-- Prove2me | Theorems.hex_b1.hex_17.Thm_SwitchingRegret_Dyadic_seq_mgf
-- name    : SwitchingRegret.Dyadic.seq_mgf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:38.633655+00:00
-- url     : https://prove2.me/theorems/b117f8ac-15ad-4c8a-97db-1b53e0937e43
-- title:
--   Sequential exponential-moment bound on a finite product of i.i.d. coordinates
-- statement:
--   Let $\nu$ be a probability measure on $\mathbb R$ and let $\omega=(\omega_0,\ldots,\omega_{N-1})$ have law $\nu^{\otimes N}$. Let $X_0,\ldots,X_{N-1}$ be measurable real functions of $\omega$ such that $X_k$ depends only on $\omega_0,\ldots,\omega_k$, and such that for every $k$ and every $\omega$,
--   $$\int \exp\bigl(X_k(\omega_0,\ldots,\omega_{k-1},x,\omega_{k+1},\ldots)\bigr)\,\nu(dx)\le1 .$$
--   Then
--   $$\mathbb E\Bigl[\exp\Bigl(\sum_{k<N}X_k\Bigr)\Bigr]\le1 .$$
--
--   This is the supermartingale (iterated conditioning) inequality behind Freedman-type and implicit-exploration concentration bounds; combined with Markov's inequality it yields the high-probability statements of Lemmas A.3 and A.4, and gated increments give the uniform-over-prefixes versions.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Appendix A.7.2 (martingale/Freedman and implicit-exploration arguments, Lemmas A.3 and A.4)

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem seq_mgf {N : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : Fin N → (Fin N → ℝ) → ℝ)
    (hmeas : ∀ k, Measurable (X k))
    (hadapt : ∀ k (ω ω' : Fin N → ℝ), (∀ m, m ≤ k → ω m = ω' m) → X k ω = X k ω')
    (hstep : ∀ k (ω : Fin N → ℝ),
      ∫⁻ x, ENNReal.ofReal (Real.exp (X k (Function.update ω k x))) ∂ν ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ k, X k ω)) ∂(Measure.pi fun _ : Fin N => ν) ≤ 1 := by sorry

end SwitchingRegret.Dyadic
