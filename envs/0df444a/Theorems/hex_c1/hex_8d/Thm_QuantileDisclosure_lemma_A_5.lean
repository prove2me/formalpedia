-- Prove2me | Theorems.hex_c1.hex_8d.Thm_QuantileDisclosure_lemma_A_5
-- name    : QuantileDisclosure.lemma_A_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:05.251816+00:00
-- url     : https://prove2.me/theorems/c18dba72-e355-54ea-b864-7f9847d4f47c
-- title:
--   Lemma A.5 (corrected: transformed-type Myer revenue) — no-information bounds
-- statement:
--   For every CMRS separable representation, Opt is at most $E_F[b]\,\mathrm{Myer}(u_\#D)+E_F[a]$, no-information revenue is at least the maximum of these two summands, and hence it is a factor-two approximation.
--
--   Differences from the source:
--   - correction: Myer is the monopoly revenue of $\theta$ → Myer is the monopoly revenue of $u(\theta)$; reason: the printed general bound fails for $v=2\theta+\omega$, while the proof prices the transformed type
--   - reading: Assumption 2 (CMRS): v increasing in quality with the printed ratio of type-derivatives equal to tau(omega1)/tau(omega2) → v non-decreasing in quality, differentiable in type on [0,1], and dv/dtheta(theta,omega1)*tau(omega2) = dv/dtheta(theta,omega2)*tau(omega1) for some tau not identically zero (IsCMRS); reason: the paper calls theta*omega and theta(1-omega)+omega CMRS (pp. 32, 36), which are constant in quality at a boundary type and have zero type-derivatives where the printed ratio is undefined; the cross-multiplied form is the separability the proof of Lemma A.3 uses
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
-- source:
--   arXiv:2602.01066v1, Lemma A.5, pp. 34-35 (PDF 34-35)

import Definitions.hex_24.hex_7e.Def_QuantileDisclosure_Cmrs

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma A.5 (pp. 34--35), with `Myer` repaired to be the monopoly
revenue of the transformed type `u(θ)`. -/
theorem lemma_A_5 (v : Valuation) (hv : IsCMRS v) (a b u : Quality → ℝ)
    (hrep : IsSeparableRepresentation v a b u) (F D : ProbabilityMeasure Quality)
    (S : SignalingScheme F) (hS : IsNoInformation S) :
    optimalRevenue v F D ≤
        (∫⁻ ω, ENNReal.ofReal (b ω) ∂(F : Measure Quality)) * myerRevenue u D +
          ∫⁻ ω, ENNReal.ofReal (a ω) ∂(F : Measure Quality) ∧
    max
        ((∫⁻ ω, ENNReal.ofReal (b ω) ∂(F : Measure Quality)) * myerRevenue u D)
        (∫⁻ ω, ENNReal.ofReal (a ω) ∂(F : Measure Quality)) ≤ schemeRevenue v D S ∧
    optimalRevenue v F D ≤ 2 * schemeRevenue v D S := by sorry

end QuantileDisclosure
