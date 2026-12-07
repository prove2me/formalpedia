-- Prove2me | Theorems.hex_c0.hex_df.Thm_LossyGBS_theorem_1
-- name    : LossyGBS.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:10.157104+00:00
-- url     : https://prove2.me/theorems/c0dfcced-8ab0-5e5b-bde8-4d90d7191944
-- title:
--   Theorem 1 — square-root barrier for P-classical replacement: $\inf_{\sigma\in C_M}\mathrm{TV}(P_{\eta,V_N},Q_\sigma)\ge1-e^{-c_rN\eta^2}$
-- statement:
--   Fix $r>0$ and let $c_r=[\sqrt{2n_0^2+n_0}-\sqrt2\,n_0]^2/(8(1+n_0)^3)$, $n_0=\sinh^2r$.
--
--   1. For every even $N$ and every $M\ge N$, the pair family $V_N\in\mathbb C^{M\times N}$ is a passive isometry. It sends inputs $2a-1,2a$ through $2^{-1/2}\begin{pmatrix}1&i\\1&-i\end{pmatrix}$ and leaves the other $M-N$ outputs in vacuum.
--   2. For every even $N$, $M\ge N$ and $0\le\eta\le1$,
--   $$\inf_{\sigma\in C_M}\mathrm{TV}(P_{\eta,V_N},Q_\sigma)\ge1-e^{-c_rN\eta^2},$$
--   where $C_M$ is the set of P-classical states $\sigma=\int\mu(d\alpha)|\alpha\rangle\langle\alpha|$ for an arbitrary probability measure $\mu$ on $\mathbb C^M$.
--   3. On this family the optimal error within $C_M$ is $\Theta_r(\min\{1,N\eta^2\})$. There are constants $c,C>0$, depending only on $r$, such that for every even $N$, $M\ge N$ and $0\le\eta\le1$: every $\sigma\in C_M$ has $\mathrm{TV}(P_{\eta,V_N},Q_\sigma)\ge c\min\{1,N\eta^2\}$, and some $\sigma\in C_M$ has $\mathrm{TV}(P_{\eta,V_N},Q_\sigma)\le C\min\{1,N\eta^2\}$.
--
--   Any method that replaces the input by classical light and then detects produces some $Q_\sigma$. On this family it is therefore accurate only while $N\eta^2=O_r(1)$, that is, while the mean surviving photon number is $O_r(\sqrt N)$.
--
--   Differences from the source:
--   - encoding: P_{η,V}: PNR law of N squeezed vacua and M − N vacua after uniform loss η and the interferometer V → countLaw (gaussState (I/2 + K₀)): the diagonal of the centered Gaussian density operator on ℓ²(ℕ^M) with covariance I/2 + K₀ (BosonicLearn.IsGaussianState, grouped quadratures, vacuum I/2), selected by choice; reason: Eq. (8): the lossy GBS state is exactly this Gaussian state, and a Gaussian state is determined by its characteristic function, so the choice is unique
--   - encoding: TV(P, Q) = ½ ∑ₙ |P(n) − Q(n)| (a real number) → tvDist P Q = (∑ₙ ofReal |P n − Q n|)/2 in [0, ∞]; reason: same value for probability laws; the extended sum has no summability default that could make it vanish
--   - encoding: σ = ∫µ(dα)|α⟩⟨α| ∈ C_M and its PNR distribution Q_σ → classicalLaw µ n = ∫ ∏ᵢ e^{−|αᵢ|²}|αᵢ|^{2nᵢ}/nᵢ! dµ(α) for a Borel probability measure µ on ℂ^M; reason: Q_σ depends on σ only through µ, as stated after Eq. (2); every µ is allowed
--   - encoding: outputs and inputs labelled 1, …, M; pair a uses inputs and outputs 2a − 1, 2a → Fin M (0-based); pair a uses 2a, 2a + 1; reason: relabelling only
--   - reading: there is a passive isometry V_N → the explicit pair family pairIsometry M N, with a clause that it is an isometry; reason: the proof sketch specifies V_N; it depends only on N and M, not on η or σ
--   - reading: inf over σ ∈ C_M of TV ≥ bound; optimal error Θ_r(min{1, Nη²}) → ∀ µ, TV ≥ bound; ∃ c, C > 0 (depending on r only) with ∀ µ, TV ≥ c·min{1, Nη²} and ∃ µ with TV ≤ C·min{1, Nη²}; reason: a lower bound on an infimum is a bound for every element; Θ is read two-sided and uniform in N, M, η, the upper side being witnessed by a classical state as in SM p. 2
-- source:
--   Youngrong Lim, Classical Simulation of Lossy Gaussian Boson Sampling beyond Square-Root Regime, arXiv:2610.06526v1, Theorem 1, p. 2, Eq. (3); SM pp. 1–2 (PDF 7–8), Sec. SI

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

/-- **Theorem 1** (Lower bound on P classical replacement; arXiv:2610.06526v1, p. 2, Eq. (3);
matching upper bound SM p. 2, PDF 8).  Fix `r > 0`.
1. For every even `N` and `M ≥ N` the pair family `V_N` is an isometry.
2. For every even `N`, `M ≥ N`, `0 ≤ η ≤ 1` and every P-classical state `σ = ∫µ(dα)|α⟩⟨α|`
   (`µ` any Borel probability measure on `ℂ^M`):
   `TV(P_{η,V_N}, Q_σ) ≥ 1 − e^{−c_r N η²}`, i.e. `inf_{σ ∈ C_M} TV(P_{η,V_N}, Q_σ) ≥ 1 − e^{−c_r N η²}`.
3. (`Θ_r(min{1, Nη²})`) there are `c, C > 0` depending only on `r` such that, on this family, every
   `σ ∈ C_M` has `TV ≥ c min{1, Nη²}` and some `σ ∈ C_M` has `TV ≤ C min{1, Nη²}`. -/
theorem theorem_1 (r : ℝ) (hr : 0 < r) :
    (∀ N M : ℕ, Even N → N ≤ M → IsIsometry (pairIsometry M N)) ∧
    (∀ N M : ℕ, Even N → N ≤ M → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
      ∀ μ : Measure (Fin M → ℂ), IsProbabilityMeasure μ →
        ENNReal.ofReal (1 - Real.exp (-(cr r * N * η ^ 2))) ≤
          tvDist (targetLaw r η (pairIsometry M N)) (classicalLaw μ)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N M : ℕ, Even N → N ≤ M → ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        (∀ μ : Measure (Fin M → ℂ), IsProbabilityMeasure μ →
          ENNReal.ofReal (c * min 1 (N * η ^ 2)) ≤
            tvDist (targetLaw r η (pairIsometry M N)) (classicalLaw μ)) ∧
        ∃ μ : Measure (Fin M → ℂ), IsProbabilityMeasure μ ∧
          tvDist (targetLaw r η (pairIsometry M N)) (classicalLaw μ) ≤
            ENNReal.ofReal (C * min 1 (N * η ^ 2)) := by sorry

end LossyGBS
