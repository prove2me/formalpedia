-- Prove2me | Theorems.hex_4a.hex_54.Thm_GMCPBandit_Regret_regret_round_expectation
-- name    : GMCPBandit.Regret.regret_round_expectation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:03:17.277445+00:00
-- url     : https://prove2.me/theorems/4a545a6a-a029-5588-8115-0e002c540dfc
-- title:
--   Expected regret of one round: $2R_{\max}\mathbb P(\text{explore})+2R_{\max}\mathbb P(\text{inaccurate})+4|\mathcal K|^2CR_{\max}L^2M$
-- statement:
--   Assume A.1, A.2 (with constant $C$), A.3 and A.5 with $|\mathcal K|\ge2$, and run the G-MCP-Bandit on the random primitives with parameters $\theta$ ($a>0$, threshold $h$), a 2sWL selection rule and a tie-breaking rule. Fix $t\ge0$ with $\lambda_2(t)\ge0$, and suppose that for some $M\ge0$ every decision $i\in\mathcal K_o$ satisfies
--   $$
--   \mathbb E\big[\|\beta^{\rm whole}_i(t)-\beta_i\|_1^2\big]\le M .
--   $$
--   Let $L=R_{\max}e^{2\sigma'x_{\max}b}\sigma'x_{\max}$ with $\sigma'=\max\{\sigma,\sigma_2\}$. Then the expected regret of round $t+1$ satisfies
--   $$
--   \mathbb E\Big[\max_k\mu(X_{t+1}^\top\beta_k)-\mu(X_{t+1}^\top\beta_{\pi_{t+1}})\Big]\le 2R_{\max}\,\mathbb P(\mathcal D_{t+1}=1)+2R_{\max}\,\mathbb P\Big(\exists j:\ \big|\mu(X_{t+1}^\top\beta^{\rm random}_j(t))-\mu(X_{t+1}^\top\beta_j)\big|>\tfrac h4\Big)+4|\mathcal K|^2\,C\,R_{\max}\,L^2M .
--   $$
--
--   This is the expectation step of the proof of Theorem 1 (pp. ec12–ec14). It takes the per-round majorant `regret_round_majorant` in expectation. The covariate $X_{t+1}$ is independent of the history up to time $t$, on which the whole-sample estimates depend. So the margin condition A.2 bounds the expected margin term of each pair $i\neq j$ by $C R_{\max}\,\mathbb E[L^2(E_i+E_j)^2]\le 4CR_{\max}L^2M$. With $M=O(1/t)$ (Proposition 6 in mean square), $\mathbb P(\mathcal D_{t+1}=1)\le t_0/(t+1)$, and the first-level failure probability $O(1/t^2)$, summing over the rounds gives the $O(\log T)$ regret.
--
--   **Formalization Note** The proof expresses each $\beta^{\rm whole}_i(t)$ as a measurable function of the history $(X_s,R_s,\mathcal D\text{-coins})_{s\le t}$ together with the coins of round $t+1$. It applies `indep_lintegral_le` with the history independent of $X_{t+1}$, whose law is $\mathcal P_x$.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec12–ec14, proof of Theorem 1, (EC.36)–(EC.44); A.2 (p. 8)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

open Classical in
/-- **Expected regret of one round** (proof of Theorem 1, pp. ec12–ec14). If every whole-sample
estimator of an optimal-region decision has mean squared `ℓ₁` error at most `M` at time `t`, the expected
regret of round `t+1` is at most `2R_max ℙ(𝒟_{t+1}=1) + 2R_max ℙ(some random-sample prediction at
X_{t+1} is off by more than h/4) + 4|𝒦|² C R_max L² M`, with `L = R_max e^{2σ'x_max b} σ' x_max`,
`σ' = max σ σ₂` and `C` the margin constant of A.2. -/
theorem regret_round_expectation {d K : ℕ} [NeZero K] (hK : 2 ≤ K) (𝒳 : Set (Fin d → ℝ))
    (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
    (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b h pstar σ σ2 σ3 C : ℝ) (Ko Ks : Finset (Fin K))
    (hglm : IsGLMFamily ν g Rmax) (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA2 : A2 PX ν g β Rmax C)
    (hA3 : A3 𝒳 PX ν g β Ko Ks h pstar) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (sel : WLSelector d) (hsel : IsWLSelector g Rmax b sel) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (hθh : θ.h = h) (ha : 0 < θ.a)
    (t : ℕ) (hlam : 0 ≤ lam2 θ.lam20 d t) (M : ℝ) (hM : 0 ≤ M)
    (hE : ∀ i ∈ Ko, ∫⁻ ω, ENNReal.ofReal (l1 (betaWhole ν g sel tb θ X R V A i t ω - β i) ^ 2) ∂P ≤
      ENNReal.ofReal M) :
    ∫ ω, ((⨆ k, meanFn ν g (X (t + 1) ω ⬝ᵥ β k)) -
        meanFn ν g (X (t + 1) ω ⬝ᵥ β (arm ν g sel tb θ X R V A ω (t + 1)))) ∂P ≤
      2 * Rmax * P.real {ω | explore θ.t0 (fun s => V s ω) (t + 1)} +
      2 * Rmax * P.real {ω | ∃ j : Fin K, h / 4 <
          |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) -
            meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} +
      (K : ℝ) ^ 2 * (4 * C * Rmax *
        (Rmax * Real.exp (2 * max σ σ2 * xmax * b) * max σ σ2 * xmax) ^ 2 * M) := by sorry

end GMCPBandit.Regret
