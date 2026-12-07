-- Prove2me | Theorems.hex_62.hex_01.Thm_LossyGBS_eq_S43
-- name    : LossyGBS.eq_S43
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:14.323709+00:00
-- url     : https://prove2.me/theorems/6201200e-9bbf-5342-a68a-0d41014853d9
-- title:
--   Eq. (S43) — finite-parameter bound $\mathrm{TV}(P,Q_{\rm pair})\le\Pr(J\ge2)=1-(1-q)^\alpha(1+\alpha q)$
-- statement:
--   Let $M=N\ge1$, let $U\in\mathbb C^{N\times N}$ be unitary with $W=UU^T$, and let $r>0$. Put $\alpha=N/2$, $\tau=\eta m_0/(1+\eta n_0)$, $q=\tau^2$, $g=\eta n_0(1-\eta)/(1+\eta n_0)$ and $G=1+g$. Let $0\le\eta\le1$ and $J\sim\mathrm{NB}(\alpha,1-q)$. Then
--   $$\mathrm{TV}(P_{\eta,U},Q_{\rm pair})\le\Pr(J\ge2)=1-(1-q)^\alpha(1+\alpha q).$$
--
--   The pair sampler is exact on the sectors $J=0,1$, so its error is at most the probability of two or more core pairs.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)| (a real number) → tvDist P Q = (∑ₙ ofReal |P n − Q n|)/2 in [0, ∞]; reason: same value for probability laws; the extended sum has no summability default that could make it vanish
--   - encoding: M = N inputs, α = N/2 (N not restricted) → 0 < N; reason: excludes only the empty system, where NB(0, ·) and the endpoint law are degenerate
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (S43), SM p. 7 (PDF 13)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_ef.hex_4b.Def_LossyGBS_Setup
import Definitions.hex_ce.hex_e1.Def_LossyGBS_Sampler
import Definitions.hex_31.hex_d6.Def_LossyGBS_Reset
import Definitions.hex_28.hex_9d.Def_LossyGBS_Pair
open scoped ENNReal Matrix
open MeasureTheory Filter Topology Asymptotics
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

namespace LossyGBS

/-- **Eq. (S43)** (finite parameter bound; arXiv:2610.06526v1, SM p. 7, PDF 13).  Let `M = N ≥ 1`,
`U` unitary, `r > 0`, `0 ≤ η ≤ 1`, `α = N/2`, `q = τ²`.  Then
`TV(P, Q_pair) ≤ Pr(J ≥ 2) = 1 − (1 − q)^α(1 + αq)`, `J ∼ NB(α, 1 − q)`. -/
theorem eq_S43 (N : ℕ) (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsIsometry U)
    (r : ℝ) (hr : 0 < r) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    tvDist (targetLaw r η U) (pairLaw U r η) ≤
      ENNReal.ofReal (∑' j : ℕ, if 2 ≤ j then pairNB N r η j else 0) ∧
    (∑' j : ℕ, if 2 ≤ j then pairNB N r η j else 0) =
      1 - (1 - pairQ r η) ^ ((N : ℝ) / 2) * (1 + (N : ℝ) / 2 * pairQ r η) := by sorry

end LossyGBS
