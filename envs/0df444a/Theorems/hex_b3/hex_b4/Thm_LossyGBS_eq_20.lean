-- Prove2me | Theorems.hex_b3.hex_b4.Thm_LossyGBS_eq_20
-- name    : LossyGBS.eq_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:40.315553+00:00
-- url     : https://prove2.me/theorems/b3b4e3e8-e7fc-5b83-a20a-97893b8d4d65
-- title:
--   Eq. (20) — pair construction: $\mathrm{TV}(P,Q_{\rm pair})\le\tfrac34\sqrt{Nx^4}$ for $x=(n_0+1)\eta\le1/16$, $Nx^4\le1/64$
-- statement:
--   Let $M=N\ge1$, let $U\in\mathbb C^{N\times N}$ be unitary with $W=UU^T$, and let $r>0$. Put $\alpha=N/2$, $\tau=\eta m_0/(1+\eta n_0)$, $q=\tau^2$, $g=\eta n_0(1-\eta)/(1+\eta n_0)$ and $G=1+g$. Let $\eta\ge0$ and $x=(n_0+1)\eta$, and assume $x\le1/16$ and $Nx^4\le1/64$. Then
--   $$\mathrm{TV}(P_{\eta,U},Q_{\rm pair})\le\frac{651030344}{884053125}\sqrt{Nx^4}\le\frac34\sqrt{Nx^4}.$$
--
--   The error is $O_r(\sqrt N\eta^2)$. Taking $\eta\propto N^{-1/4}$ at fixed $r$ and accuracy lets the mean surviving photon number grow as $N^{3/4}$ when every input mode is equally squeezed.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)| (a real number) → tvDist P Q = (∑ₙ ofReal |P n − Q n|)/2 in [0, ∞]; reason: same value for probability laws; the extended sum has no summability default that could make it vanish
--   - encoding: M = N inputs, α = N/2 (N not restricted) → 0 < N; reason: excludes only the empty system, where NB(0, ·) and the endpoint law are degenerate
--   - encoding: 0 ≤ η ≤ 1 (standing), x ≤ 1/16, Nx⁴ ≤ 1/64 → 0 ≤ η, x ≤ 1/16, N x⁴ ≤ 1/64; reason: η ≤ 1 follows from x = (n₀ + 1)η ≤ 1/16
--   - reading: Eq. (20) and the sharper constant of (S57) → both bounds, with 651030344/884053125 and with 3/4; reason: (S57) is the displayed source of (20)
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Eq. (20), p. 5; Eqs. (S55)–(S57), SM p. 9 (PDF 15)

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

/-- **Eq. (20)** with **(S57)** (pair construction; arXiv:2610.06526v1, p. 5; SM p. 9, PDF 15).  Let
`M = N ≥ 1`, `U` unitary, `r > 0`, `η ≥ 0`, `x = (n₀ + 1)η` with `x ≤ 1/16` and `N x⁴ ≤ 1/64`.
Then `TV(P, Q_pair) ≤ (651030344/884053125) √(N x⁴) ≤ (3/4) √(N x⁴)`. -/
theorem eq_20 (N : ℕ) (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) (hU : IsIsometry U)
    (r : ℝ) (hr : 0 < r) (η : ℝ) (hη0 : 0 ≤ η)
    (hx : (n0 r + 1) * η ≤ 1 / 16) (hNx : (N : ℝ) * ((n0 r + 1) * η) ^ 4 ≤ 1 / 64) :
    tvDist (targetLaw r η U) (pairLaw U r η) ≤
      ENNReal.ofReal (651030344 / 884053125 * Real.sqrt (N * ((n0 r + 1) * η) ^ 4)) ∧
    tvDist (targetLaw r η U) (pairLaw U r η) ≤
      ENNReal.ofReal (3 / 4 * Real.sqrt (N * ((n0 r + 1) * η) ^ 4)) := by sorry

end LossyGBS
