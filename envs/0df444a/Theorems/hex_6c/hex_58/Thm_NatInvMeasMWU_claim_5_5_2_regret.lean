-- Prove2me | Theorems.hex_6c.hex_58.Thm_NatInvMeasMWU_claim_5_5_2_regret
-- name    : NatInvMeasMWU.claim_5_5_2_regret
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:00.942306+00:00
-- url     : https://prove2.me/theorems/6c586c4c-1ab7-5473-8cc2-a18f1bec0be1
-- title:
--   Section 5.5.2 regret claim — the time-average regret of MWU play is N times the average of (x−b)², a space average for an invariant measure, and is lowest at Nash-equilibrium play
-- statement:
--   Let $N>0$, $a>0$, $b\in(0,1)$, $x\in(0,1)$, and let $x_1=x$, $x_{n+1}=f_{MW}(x_n)$ with expected regret $R_T$ against the cost vectors $c_n=(c(1)(x_n),c(2)(x_n))$. (1) $R_T/T-N\cdot\frac1T\sum_{n=1}^T(x_n-b)^2\to0$. (2) If $R_{T_i}/T_i\to L$ along some $T_i\to\infty$, there is an $f_{MW}$-invariant probability measure $\mu$ with $\mu(\omega(x,f_{MW}))=1$ and $L=N\int(t-b)^2\,d\mu(t)$, and $L\ge0$. (3) Nash-equilibrium play ($x=b$) has $R_T=0$ for every $T$, so the limit of the time-average regret is lowest at Nash-equilibrium play.
--
--   Differences from the source:
--   - generalization: lim R_T/T = N · lim (1/T) Σ (x_n − b)², "provided this limit exists" → R_T/T − N · (1/T) Σ (x_n − b)² → 0, with no existence assumption; reason: it gives the source equality whenever either limit exists
--   - generalization: the limit of the time-average regret equals the space average of N(x − b)² for an invariant probability measure → for every limit L of R_{T_i}/T_i along any T_i → ∞, an invariant probability measure on ω(x, f_MW) with L = N ∫ (t − b)² dμ; reason: the limit along the whole sequence is the case T_i = i; Theorem 4.1, which the paper invokes, is stated along subsequences and gives support on the ω-limit set
--   - reading: "the limit of the time average regret is the lowest in the Nash equilibrium play" → L ≥ 0 and R_T = 0 for every T when x = b; reason: Nash-equilibrium play stays at b, where the regret is 0
--   - encoding: x_1 = x and sums over n = 1, …, T → mwuTraj a b x n = x_{n+1} and sums over n ∈ range T; reason: same terms
--   - reading: population size N > 0 and Section 5 parameters → explicit binders 0 < N, 0 < a, 0 < b < 1; reason: standing assumptions of Section 5.1
--   - encoding: invariance μ(f⁻¹A) = μ(A) for every Borel A → Mathlib MeasurePreserving f μ μ (f measurable and map f μ = μ); reason: f is continuous, hence Borel measurable, so the measurability clause excludes nothing
--   - encoding: Borel measures on [0,1] and Lebesgue measure on [0,1] → measures on the subtype unitInterval = Icc 0 1, with volume the restricted Lebesgue measure; reason: same σ-algebra and same measures; f_MW is the restriction fMWI of the real formula, which maps [0,1] into itself
-- source:
--   arXiv:2607.21805v1, Section 5.5.2, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace NatInvMeasMWU

/-- **Section 5.5.2 regret claim** (arXiv:2607.21805v1, p. 17 (PDF 18)). Let `N > 0`, `a > 0`,
`b ∈ (0,1)` and `x ∈ (0,1)`, and let `x_1 = x, x_{n+1} = f_MW(x_n)` be MWU play with regret `R_T`.
1. `R_T/T − N · (1/T) ∑_{n=1}^{T} (x_n − b)² → 0`; in particular
   `lim R_T/T = N · lim (1/T) ∑_{n=1}^{T} (x_n − b)²` whenever either limit exists.
2. Whenever `R_{T_i}/T_i → L` along some `T_i → ∞`, there is an `f_MW`-invariant probability
   measure `μ` on the ω-limit set `ω(x, f_MW)` with `L = N ∫ (t − b)² dμ(t)`, and `L ≥ 0`.
3. Nash-equilibrium play (`x = b`, so `x_n = b` for all `n`) has regret `R_T = 0` for every `T`;
   hence by 2 the limit of the time-average regret is lowest for Nash-equilibrium play. -/
theorem claim_5_5_2_regret (N a b : ℝ) (hN : 0 < N) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (x : unitInterval) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    Tendsto (fun T : ℕ => regret N a b x T / T -
        N * ((T : ℝ)⁻¹ * ∑ n ∈ Finset.range T, (mwuTraj a b x n - b) ^ 2)) atTop (𝓝 0) ∧
    (∀ (Tseq : ℕ → ℕ) (L : ℝ), Tendsto Tseq atTop atTop →
      Tendsto (fun i : ℕ => regret N a b x (Tseq i) / (Tseq i : ℝ)) atTop (𝓝 L) →
      ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ μ (omegaLim (fMWI a b) x) = 1 ∧
        MeasurePreserving (fMWI a b) μ μ ∧ L = N * ∫ t, ((t : ℝ) - b) ^ 2 ∂μ ∧ 0 ≤ L) ∧
    ∀ T : ℕ, regret N a b b T = 0 := by sorry

end NatInvMeasMWU
