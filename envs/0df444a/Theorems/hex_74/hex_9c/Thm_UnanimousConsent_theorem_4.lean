-- Prove2me | Theorems.hex_74.hex_9c.Thm_UnanimousConsent_theorem_4
-- name    : UnanimousConsent.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:00.472394+00:00
-- url     : https://prove2.me/theorems/749c6bd1-21a2-5213-b63b-1d3361c374d5
-- title:
--   Theorem 4 — negative alignment: concave v gives ∅ or an interval [θ*, θ**] ∋ 0; convex v gives ∅ or a tail set
-- statement:
--   **Theorem 4** (Negative alignment). In Section 4 ($u(\theta)=\theta$), suppose the players' preferences are negatively aligned.
--   (a) If $v(\theta,\lambda)$ is concave in $\theta$ for any $\lambda$, the optimal test is either $\Theta_1^*=\emptyset$ or an interval test with $\Theta_1^*=[\theta^*,\theta^{**}]$, where $\theta^*\le0\le\theta^{**}$.
--   (b) If $v(\theta,\lambda)$ is convex in $\theta$ for any $\lambda$, the optimal test is either $\Theta_1^*=\emptyset$ or a tail test with $\Theta_1^*=[-1,\theta^{**}]\cup[\theta^*,1]$, where $\theta^{**}\le\theta^*$.
--
--   Formally: in (a) some solution of (P\*) is $\emptyset$ or $\Theta\cap[\theta^*,\theta^{**}]$ with $\theta^*<\theta^{**}$, $\theta^*\le0\le\theta^{**}$; in (b) some solution is $\emptyset$ or $\Theta\cap((-\infty,\theta^{**}]\cup[\theta^*,\infty))$ with $\theta^{**}\le\theta^*$.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - encoding: u(θ) = θ (Section 4 normalization, p. 16) → E.u θ = θ for θ ∈ Θ; reason: only the values of u on Θ enter
--   - reading: "the optimal test" (a solution Θ*₁ of Problem (P*)) → a solution of Problem (P*) as defined in Theorem 2; reason: Theorem 2 shows that the deterministic binary test of a (P*) solution is an optimal test
--   - reading: "the optimal test is either ∅ or an interval (tail) test" → some solution of (P*) has this form; reason: as in Theorem 3, the universal reading fails when the optimal value is 0
--   - reading: "decreasing", "concave", "convex" in θ → AntitoneOn, ConcaveOn, ConvexOn on Θ, for every λ ∈ Λ; reason: "decreasing" read weakly; the paper's v is defined on Θ × Λ
--   - encoding: [θ*, θ**] and [−1, θ**] ∪ [θ*, 1] → Θ ∩ [θ*, θ**] and Θ ∩ ((−∞, θ**] ∪ [θ*, ∞)), endpoints unrestricted; reason: Definition 3 note and footnote 24 allow degenerate endpoints outside [−1, 1]
--   - reading: interval test (Definition 3(b)) in (a); θ** ≤ θ* in (b) → θ* < θ** in (a); θ** ≤ θ* in (b), as printed in the theorem; reason: Definition 3(b) requires θ* < θ**; in (b) the theorem prints the weak inequality (θ** = θ* gives Θ)
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Theorem 4, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes

open MeasureTheory Set

namespace UnanimousConsent

/-- **Theorem 4** (Negative alignment; arXiv:2405.18521v3, p. 17). With `u(θ) = θ` (Section 4),
suppose the players' preferences are negatively aligned.
(a) If `v(θ, λ)` is concave in `θ` for every `λ`, the optimal test is either `Θ₁* = ∅` or an
interval test with `Θ₁* = [θ*, θ**]`, where `θ* ≤ 0 ≤ θ**`.
(b) If `v(θ, λ)` is convex in `θ` for every `λ`, the optimal test is either `Θ₁* = ∅` or a tail
test with `Θ₁* = [−1, θ**] ∪ [θ*, 1]`, where `θ** ≤ θ*`.
In each case some solution of Problem (P*) has the stated form. -/
theorem theorem_4 (E : Env) (hE : E.Standing) (hu : E.UIsState) (hneg : E.NegativelyAligned) :
    ((∀ l ∈ E.Λ, ConcaveOn ℝ stateSpace (fun θ => E.v θ l)) →
      ∃ Θ₁, E.SolvesPStar Θ₁ ∧
        (Θ₁ = ∅ ∨ ∃ θs θss : ℝ, θs < θss ∧ θs ≤ 0 ∧ 0 ≤ θss ∧ Θ₁ = intervalSet θs θss)) ∧
    ((∀ l ∈ E.Λ, ConvexOn ℝ stateSpace (fun θ => E.v θ l)) →
      ∃ Θ₁, E.SolvesPStar Θ₁ ∧
        (Θ₁ = ∅ ∨ ∃ θs θss : ℝ, θss ≤ θs ∧ Θ₁ = tailSet θss θs)) := by sorry

end UnanimousConsent
