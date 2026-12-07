-- Prove2me | Theorems.hex_af.hex_50.Thm_LossyGBS_theorem_2
-- name    : LossyGBS.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:30.597992+00:00
-- url     : https://prove2.me/theorems/af504746-51cb-54f4-af12-cb4e73f9545e
-- title:
--   Theorem 2 — classical sampling beyond the square-root barrier: $\mathrm{TV}(P_{\eta,V},Q_G)\le\min\{1,C_3(r)N\eta^3\}$
-- statement:
--   For every $r>0$ there is a constant $C_3(r)$, independent of $M$, $N$ and $V$, with the following property. For all $N\le M$, every isometry $V\in\mathbb C^{M\times N}$ and every $0\le\eta\le1$, the centered detection-approximation sampler $Q_G$ satisfies:
--
--   1. **Accuracy.**
--   $$\mathrm{TV}(P_{\eta,V},Q_G)\le\min\{1,C_3(r)\,N\eta^3\}.$$
--   2. **Polynomial expected cost.** The sampler runs $L+1$ steps with $\mathbb EL\le N\eta n_0$. Each step is a fixed finite sequence of closed-form operations on $2N\times2N$ matrices (Eq. (S29)). For $K=OXO^T$ and $A_i=R_i^TR_i$ (with $\sum_iA_i=I_{2N}$):
--      - the rate is $\lambda_i=\tfrac12\operatorname{Tr}(A_iX)$;
--      - the flow is $F_t(OXO^T)=O\,e^{-t}X[I+(1-e^{-t})X]^{-1}O^T$;
--      - the reset increment is $\Delta_i=O\,(XA_iX/\lambda_i)\,O^T$;
--      - the survival function is $S_K(t)=\det[I_{2N}+(1-e^{-t})X]^{-1/2}$, and the stopping probability is $\det(I_{2N}+X)^{-1/2}$.
--
--   Here $P_{\eta,V}$ is the full photon-number distribution on $\mathbb N^M$ of $N$ squeezed vacua of squeezing $r$ and $M-N$ vacua after uniform loss $\eta$ and the interferometer $V$. Output collisions are included, and there is no restriction on depth or connectivity.
--
--   Taking $\eta=c_0N^{-1/3}$ with a small fixed $c_0$ allows a mean surviving photon number $N_{\rm out}=N\eta n_0\propto N^{2/3}$ at fixed accuracy. This goes beyond the $\sqrt N$ barrier that Theorem 1 establishes for classical-light replacement.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)| (a real number) → tvDist P Q = (∑ₙ ofReal |P n − Q n|)/2 in [0, ∞]; reason: same value for probability laws; the extended sum has no summability default that could make it vanish
--   - encoding: Q_G: stop with probability S_K(∞), else invert S_K(t) = ξ for ξ uniform on (S_K(∞), 1), flow, choose i ∝ λ_i, reset → samplerLaw: recursion on the number of clicks, next click at time t in output i with density S_K(t) λ_i(F_t K), then reset; output n after exactly |n| clicks; reason: −d/dt S_K(t) = S_K(t) ∑ᵢ λᵢ(F_t K) because ∑ᵢ Πᵢ = I, so the two descriptions give the same law of the counts
--   - reading: there is a randomized classical algorithm whose output distribution Q satisfies (7) → Q is Q_G, the centered detection-approximation sampler; reason: the algorithm constructed in the proof (p. 3; SM Sec. SII A)
--   - reading: polynomial expected arithmetic cost → E L ≤ N η n₀ for the number L + 1 of steps, and the reduced closed-form updates (S29) on 2N × 2N matrices with ∑ᵢ Aᵢ = I and the Sylvester reduction of the determinants; reason: the cost argument of SM Sec. SII F; the operation count O(MN + (1 + Nηn₀)(N³ + MN² + N b_inv)) with scalar inversion of S_K as a primitive follows from these facts and is not a statement about the law Q_G
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Theorem 2, p. 3, Eq. (7); SM pp. 4–5 (PDF 10–11), Eqs. (S19), (S28)–(S30)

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

/-- **Theorem 2** (Classical sampling beyond the square-root barrier; arXiv:2610.06526v1, p. 3,
Eq. (7); constant and cost in SM Secs. SII E–F, pp. 5, PDF 11, Eqs. (S28)–(S30)).
For every `r > 0` there is `C₃(r)`, independent of `M`, `N`, `V`, such that for all `N ≤ M`, every
isometry `V ∈ ℂ^{M×N}` and every `0 ≤ η ≤ 1`:
1. the output law `Q_G` of the centered detection-approximation sampler satisfies
   `TV(P_{η,V}, Q_G) ≤ min{1, C₃(r) N η³}`;
2. its expected number of clicks (the number of steps is `L + 1`) is `E L ≤ N η n₀`;
3. every step is the closed-form update on `2N × 2N` matrices (Eq. (S29)): for `K = O X Oᵀ`,
   the rates, the no-click flow, the reset increment, the survival function and the stopping
   probability are computed from `X` and `A_i = R_iᵀ R_i`, with `∑ᵢ A_i = I_{2N}`. -/
theorem theorem_2 (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ (N M : ℕ), N ≤ M → ∀ V : Matrix (Fin M) (Fin N) ℂ, IsIsometry V →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        tvDist (targetLaw r η V) (QG r η V) ≤ ENNReal.ofReal (min 1 (C * N * η ^ 3)) ∧
        expectedClicks (initialCov r η V) ≤ ENNReal.ofReal (N * η * n0 r) ∧
        ∑ i, reducedProj V i = 1 ∧
        ∀ (X : Cov N) (t : ℝ) (i : Fin M),
          rate (realify V * X * (realify V)ᵀ) i = reducedRate V X i ∧
          flow t (realify V * X * (realify V)ᵀ) = realify V * reducedFlow t X * (realify V)ᵀ ∧
          jump (realify V * X * (realify V)ᵀ) i = realify V * reducedJump V X i * (realify V)ᵀ ∧
          survival (realify V * X * (realify V)ᵀ) t =
            (Matrix.det (1 + (1 - Real.exp (-t)) • X)) ^ (-(1 / 2 : ℝ)) ∧
          stopProb (realify V * X * (realify V)ᵀ) = (Matrix.det (1 + X)) ^ (-(1 / 2 : ℝ)) := by sorry

end LossyGBS
