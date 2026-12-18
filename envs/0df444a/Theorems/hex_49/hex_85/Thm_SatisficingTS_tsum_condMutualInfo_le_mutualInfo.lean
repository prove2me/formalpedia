-- Prove2me | Theorems.hex_49.hex_85.Thm_SatisficingTS_tsum_condMutualInfo_le_mutualInfo
-- name    : SatisficingTS.tsum_condMutualInfo_le_mutualInfo
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-10-31T03:24:16.353242+00:00
-- url     : https://prove2.me/theorems/4985e9f7-972c-4984-8d83-86be72e10740
-- title:
--   Proof of Theorem 1, pp.8–9 — $\sum_{t=0}^\infty I(\tilde A;(A_t,Y_t)\mid\mathcal H_{t-1})\le I(\tilde A;\theta)$ (corrected: benchmark randomness independent of the policy's)
-- statement:
--   Work in the model of §2 with a policy $\psi$, and let $\tilde A=f(\theta,\zeta)$ be a benchmark action whose randomness $\zeta$ is independent of $(\theta,(W_t)_{t\ge0},\xi)$. Then
--   $$
--   \sum_{t=0}^{\infty} I\bigl(\tilde A;(A_t,Y_t)\mid\mathcal H_{t-1}\bigr)\le I(\tilde A;\theta).
--   $$
--
--   The total information about the benchmark gathered over the whole run is at most the mutual information between the benchmark and the parameter; the series converges because its terms are nonnegative. This is the information budget that the Cauchy–Schwarz step of Theorem 1 spends.
--
--   **Formalization Note** The series is a sum in $[0,\infty]$, always defined.
--
--   Differences from the source:
--   - correction: Ã = f(θ, ξ) with ξ independent of the disturbances, ξ being the paper's notation for the policy's exogenous randomness (§2, p.5) → Ã = f(θ, ζ) with the benchmark's randomness ζ independent of (θ, (W_t)_t, ξ) (IsBenchmark); reason: with the policy's ξ shared the theorem is false: θ constant, actions [0,1] ∪ {z₀, z₁} with µ = 1 on [0,1] and µ(z₀) = µ(z₁) = 0, noiseless Y_t = µ(A_t), ξ ~ Unif[0,1], D = 0, Ã = ξ, and the policy plays z_{b_t(ξ)} (b_t the t-th binary digit of ξ); then I(Ã;θ) = 0, I_t = log 2, E[R̃ − R_t] = 1, Γ = 1/log 2, so the bound is 0 while SRegret = 1/(1−α)
--   - encoding: H_{t−1} = (A_0, Y_0, …, A_{t−1}, Y_{t−1}), H_T → hist ψ g θ W ξ t (t entries), H_T = hist … (T+1); reason: 0-based indexing of the same tuple; no instance changes
--   - encoding: action set A and outcome set Y arbitrary → standard Borel, nonempty measurable spaces; reason: the conditional mutual information I(·;·|H_{t−1}) needs regular conditional distributions (published condMutualInfo); finite, countable and Euclidean action/outcome sets are all standard Borel
--   - encoding: measurability not stated → θ, W_t, ξ, ζ measurable; g, every ψ_t and f jointly measurable (IsModel, IsBenchmark); reason: standing convention that makes A_t, Y_t, Ã random variables; without it Measure.map is the zero measure
-- source:
--   Russo & Van Roy, Satisficing in Time-Sensitive Bandit Learning, arXiv:1803.02855v2, proof of Theorem 1, pp.8–9 ("Taking the limit as T → ∞ implies …, where, the infinite series is assured to converge by the non-negativity of mutual information")

import Mathlib
import Definitions.hex_ab.hex_ae.Def_ThompsonTutorial_InfoRatio_mutualInfo
import Definitions.hex_c2.hex_e7.Def_ThompsonTutorial_InfoRatio_condMutualInfo
import Definitions.hex_7d.hex_65.Def_SatisficingTS_IsModel
import Definitions.hex_ea.hex_7c.Def_SatisficingTS_IsBenchmark
import Definitions.hex_0f.hex_e3.Def_SatisficingTS_obs
import Definitions.hex_ee.hex_39.Def_SatisficingTS_hist
open MeasureTheory ProbabilityTheory ThompsonTutorial.InfoRatio
open scoped ENNReal

namespace SatisficingTS

/-- **Infinite-horizon information budget** (Russo & Van Roy, *Satisficing in Time-Sensitive
Bandit Learning*, arXiv:1803.02855v2, proof of Theorem 1, pp.8–9: "Taking the limit as T → ∞
implies ∑_{t=0}^∞ I(Ã; (At, Yt) | Ht−1) ≤ I(Ã; θ), where, the infinite series is assured to
converge by the non-negativity of mutual information").

In the model of §2, for a benchmark `Ã = f(θ, ζ)` whose randomness `ζ` is independent of
`(θ, (W_t)_t, ξ)`, `∑_{t=0}^∞ I(Ã; (A_t, Y_t) | H_{t−1}) ≤ I(Ã; θ)`.

**Formalization Note.** The series is an `ℝ≥0∞` `tsum` of nonnegative terms (always defined).
`(A_t, Y_t) = obs ψ g θ W ξ t`, `H_{t−1} = hist ψ g θ W ξ t` (0-based). -/
theorem tsum_condMutualInfo_le_mutualInfo
    {Ω Θ 𝒲 Ξ 𝒵 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace 𝒲]
    [MeasurableSpace Ξ] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Θ) (W : ℕ → Ω → 𝒲) (ξ : Ω → Ξ) (g : 𝒜 → Θ → 𝒲 → 𝒴)
    (ψ : (t : ℕ) → (Fin t → 𝒜 × 𝒴) → Ξ → 𝒜) (hmodel : IsModel P θ W ξ g ψ)
    (ζ : Ω → 𝒵) (f : Θ → 𝒵 → 𝒜) (hbench : IsBenchmark P θ W ξ ζ f) :
    ∑' t, condMutualInfo P (fun ω => f (θ ω) (ζ ω)) (obs ψ g θ W ξ t) (hist ψ g θ W ξ t) ≤
      mutualInfo P (fun ω => f (θ ω) (ζ ω)) θ := by sorry

end SatisficingTS
