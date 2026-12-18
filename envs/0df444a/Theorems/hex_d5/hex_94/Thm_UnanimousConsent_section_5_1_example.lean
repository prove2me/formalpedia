-- Prove2me | Theorems.hex_d5.hex_94.Thm_UnanimousConsent_section_5_1_example
-- name    : UnanimousConsent.section_5_1_example
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:07.170991+00:00
-- url     : https://prove2.me/theorems/d5942d62-84b5-5ce0-9d04-e15c53730dd6
-- title:
--   Section 5.1 example (corrected: printed optimality of the menu refuted) — the menu t₁ = [0, 1], t₂ = [1/12, 7/12] is admissible, not optimal, and beats the best single test
-- statement:
--   **Section 5.1 example** (value of screening). The state is uniform on $[-1,1]$; the agent has types $\lambda_1=2/3$, $\lambda_2=1/3$ with probabilities $1-\varepsilon$, $\varepsilon$. The threshold test $t_1$ with proposal states $[0,1]$ has $p_1=1/2$, $\mu_1=1/2$; the interval test $t_2$ with proposal states $[1/12,7/12]$ has $p_2=1/4$, $\mu_2=1/3$. It is incentive compatible for $\lambda_1$ to choose $t_1$ and $\lambda_2$ to choose $t_2$. When the principal can use a single test, for $\varepsilon$ sufficiently small the optimal single test is the threshold-$0$ test $t_1$, and the two-test menu outperforms it.
--
--   Formally: (i) $p_1,\mu_1,p_2,\mu_2$ as stated (unnormalized), and $[0,1]$ is the threshold set with $\hat\theta=0$; (ii) for every $\varepsilon\in(0,1)$ the environment satisfies the standing and Section 5 assumptions, the menu is admissible (IC-A, each test trustworthy), has value $(1-\varepsilon)/4+\varepsilon/12$, and is not an optimal mechanism; (iii) there is $\varepsilon_0>0$ such that for $\varepsilon\in(0,\varepsilon_0)$, $[0,1]$ solves (P\*) with $J=(1-\varepsilon)/4$, and $U<(1-\varepsilon)/4+\varepsilon/12$.
--
--   Differences from the source:
--   - correction: "the optimal menu consists of two tests t₁, t₂" and "as long as ϵ is sufficiently small, this test menu enables the principal to achieve the highest possible expected payoff" → its negation: for every ε ∈ (0, 1) the menu is admissible but not optimal (it still strictly beats the optimal single test); reason: false for every ε ∈ (0, 1): assigning type 2/3 the threshold set [−2δ, 1] and type 1/3 an interval set with µ = 1/3, p = 1/4 + 2δ + 3δ² (Lemma 2(c)) is admissible and has value (1−ε)(1/4 − δ²) + ε(1/12 + 2δ/3 + δ²) > (1−ε)/4 + ε/12 for small δ > 0 (0 < δ < 2ε/(3(1−2ε)) when ε < 1/2, any δ ∈ (0, 1/6) when ε ≥ 1/2); see DISPROOF.md
--   - reading: "ϵ > 0 sufficiently small" → (ii) for every ε ∈ (0, 1); (iii) ∃ ε₀ > 0, ∀ ε ∈ (0, ε₀); reason: the single-test optimum is max{(1−ε)/4, 2/9}, so ε₀ = 1/9 works; admissibility holds for every ε
--   - encoding: the menu {t₁, t₂}, λ₁ chooses t₁ and λ₂ chooses t₂ → the mechanism assigning t₂ to the report 1/3 and t₁ to every other report, with proposal after the proposal signal; reason: revelation-principle form of a menu (Section A.7)
--   - encoding: p = proposal probability, µ = expected state upon proposal → G(Θ₁) = p and ∫_{Θ₁} θ dG = pµ; reason: unnormalized conditional means
--   - encoding: "the optimal single test" → the maximum U of Problem (P*) in this environment; reason: Theorem 2
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 5.1, pp. 21-22 (PDF 22-23)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening
import Definitions.hex_f0.hex_02.Def_UnanimousConsent_Examples

open MeasureTheory Set

namespace UnanimousConsent

/-- **Section 5.1 example** (value of screening; arXiv:2405.18521v3, p. 21), corrected. State
uniform on `[−1, 1]`, types `λ₁ = 2/3`, `λ₂ = 1/3` with probabilities `1 − ε`, `ε`. The threshold
test `t₁` with proposal states `[0, 1]` has `p₁ = 1/2`, `µ₁ = 1/2`; the interval test `t₂` with
proposal states `[1/12, 7/12]` has `p₂ = 1/4`, `µ₂ = 1/3`. For every `ε ∈ (0, 1)` the menu
assigning `t₁` to `λ₁` and `t₂` to `λ₂` is incentive compatible and trustworthy (admissible), with
value `(1 − ε)/4 + ε/12`, but it is not an optimal menu (refuting the printed claim that it
achieves the highest possible payoff for small `ε`). For `ε` sufficiently small, the optimal
single test is the threshold-0 test `t₁`, with value `(1 − ε)/4`, and the two-test menu strictly
outperforms it.
(The printed optimality claim is false for every `ε ∈ (0, 1)`; its negation is stated instead.) -/
theorem section_5_1_example :
    sec51T1 = thresholdSet 0 ∧
    uniformPrior.real sec51T1 = 1 / 2 ∧ ∫ θ in sec51T1, θ ∂uniformPrior = 1 / 2 * (1 / 2) ∧
    uniformPrior.real sec51T2 = 1 / 4 ∧ ∫ θ in sec51T2, θ ∂uniformPrior = 1 / 4 * (1 / 3) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      (sec51Env ε).Standing ∧ (sec51Env ε).IsSec5 ∧ sec51Menu.IsAdmissible (sec51Env ε) ∧
        sec51Menu.value (sec51Env ε) = (1 - ε) / 4 + ε / 12 ∧
        ¬ sec51Menu.IsOptimal (sec51Env ε)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (sec51Env ε).SolvesPStar sec51T1 ∧ (sec51Env ε).J sec51T1 = (1 - ε) / 4 ∧
        (sec51Env ε).optValue < (1 - ε) / 4 + ε / 12 := by sorry

end UnanimousConsent
