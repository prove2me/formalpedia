-- Prove2me | Theorems.hex_62.hex_b1.Thm_PersuasionStopping_theorem_1_v2
-- name    : PersuasionStopping.theorem_1_v2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:29:34.069979+00:00
-- url     : https://prove2.me/theorems/62b10298-ea59-5885-9891-d91e1388eabb
-- title:
--   Theorem 1 — first-order characterization of the relaxed problem (R): sufficiency and, under Assumptions 1-2, necessity
-- statement:
--   Throughout, the agent's indirect utility $U(\cdot,t)$ is Lipschitz on $\Delta(\Theta)$ uniformly in $t\in T$: there is $K$ with $|U(\mu,t)-U(\nu,t)|\le K\sum_{\theta}|\mu(\theta)-\nu(\theta)|$ for all $\mu,\nu\in\Delta(\Theta)$ and $t\in T$ (as it is for $U(\mu,t)=\max_{a,\,s\ge t}\sum_\theta u(\theta,a,s)\mu(\theta)$ with $u$ bounded).
--
--   **Sufficiency.** Let $f\in\Delta_{\mu_0}$. If there exist $\Lambda\in B(T^\circ)$, $a\in\mathbb R^\Theta$ and a selection $\gamma$ of subgradients such that $l_{f,\Lambda}(\mu,t)\le a\cdot\mu$ on $\Delta(\Theta)\times T$ with equality at every point of the support of $f$ (FOC), $f$ satisfies (OC-C), and $L(f,\Lambda)=E_f[V]$, then $f$ solves (R).
--
--   **Necessity.** Under Assumptions 1 and 2, for every solution $f$ of (R) there exist $\Lambda$ solving (D) (a minimizer of $\Lambda\mapsto\sup_{f}L(f,\Lambda)$ over $B(T^\circ)$), $a\in\mathbb R^\Theta$ and a selection of subgradients such that (FOC) holds.
--
--   Differences from the source:
--   - reading: B(T°) = positive Borel measures on T° → finite positive Borel measures on ℝ with no mass outside [0, Tbar); reason: Λ(t) = Λ([0,t)) is used as a real cumulative function throughout (pp. 7, 37, 47)
--   - encoding: ∇_μU(μ̂_τ, τ), "any selection of subgradients" at the continuation belief → γ(τ) a subgradient of the degree-1 homogeneous extension of U(·,τ) on ℝ^Θ_{≥0} at ∫_{y>τ} μ df, for every τ ∈ T°; reason: by homogeneity the subgradients at f(τ′>τ)·μ̂_τ and at μ̂_τ coincide when f(τ′>τ) > 0; when nothing continues the point is 0, as in the necessity proof (p. 33)
--   - reading: a selection of subgradients → γ depends on τ only and is Λ-integrable; reason: l_{f,Λ} integrates ∇U(μ̂_τ,τ) dΛ(τ) (p. 7), which needs a function of τ with an integral
--   - reading: equality on the support of f → equality at every point of the topological support of f; reason: the support of a measure is its topological support
--   - encoding: complementary slackness L(f,Λ) = E_f[V] → G(f) is Λ-integrable and L(f,Λ) = ∫ V df; reason: keeps ∫ G(f) dΛ from taking Lean's default value 0
--   - encoding: Λ solving (D) → DualOptD Λ: Λ ∈ B(T°) and sup_f L(f,Λ) = inf_Λ′ sup_f L(f,Λ′) in EReal; reason: the dual half of "f, Λ solve (D)"; f itself solves (R)
--   - reading: compact time space T, "a continuous interval throughout the body" → T = [0, Tbar] with Tbar > 0; reason: the body's convention (Section 4 writes T = [0, T̄]); the continuum is kept, finite T is not used
--   - encoding: U and V indirect utilities (no measurability stated) → U and V Borel measurable (Model.Standing); reason: makes ∫ V df and ∫ U df Lebesgue integrals; excludes no case in which the paper's integrals are defined
--   - encoding: U(μ, t) = max_{a, s ≥ t} Σ_θ u(θ, a, s) μ(θ) with u bounded (pp. 5-6) → in addition to Model.Standing, U(·, t) is Lipschitz on Δ(Θ) in the ℓ¹ distance with a constant K independent of t ∈ T; reason: a maximum of linear functions with coefficients bounded by sup|u| is sup|u|-Lipschitz, and this is what gives subgradients of U at every belief, including boundary beliefs; boundedness and convexity alone do not
--
--   **Formalization Note.** This statement supersedes `PersuasionStopping.theorem_1`, which assumed only that $U$ is bounded, Borel, convex in $\mu$ and decreasing in $t$. That version was disproved with $U(\mu,t)=-\sqrt{\mu_R}$, whose slope is infinite at the boundary of the simplex, so that no selection of subgradients exists for a solution of (R) that continues at a boundary belief. The only change is the Lipschitz hypothesis.
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Theorem 1, pp. 7-8

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Theorem 1** (First-order characterization; Koh, Sanguanmoo & Zhong, *Persuasion and Optimal
Stopping*, arXiv:2406.12278v4, Theorem 1, pp. 7-8).

*Sufficiency.* A joint distribution `f ∈ Δ_{μ0}` solves (R) if there exist `Λ ∈ B(T°)`, `a ∈ ℝ^Θ`
and a selection of subgradients `γ` such that `l_{f,Λ}(μ, t) ≤ a · μ` with equality on the support
of `f` (FOC), `f` satisfies (OC-C), and `L(f, Λ) = E_f[V]`.

*Necessity.* Under Assumptions 1 and 2, for every solution `f` of (R) there exist `Λ` solving (D)
(a minimizer of `Λ ↦ sup_f L(f, Λ)`), `a ∈ ℝ^Θ` and a selection of subgradients with (FOC).

**Formalization Note.** `hLip`: `U(·, t)` is Lipschitz on `Δ(Θ)`, uniformly in `t ∈ T`. In the
paper `U(μ, t) = max_{a, s ≥ t} ∑_θ u(θ, a, s) μ(θ)` with `u` bounded (p. 5-6), so
`|U(μ, t) − U(ν, t)| ≤ sup|u| · ∑_θ |μ(θ) − ν(θ)|`. This hypothesis is the only difference from the
superseded `PersuasionStopping.theorem_1`: `Model.Standing` alone admits convex bounded `U` with
infinite slope at the boundary of the simplex (e.g. `−√μ_R`), which have no subgradient there. -/
theorem theorem_1_v2 {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (hLip : ∃ K : ℝ, ∀ t ∈ M.T, ∀ μ ∈ stdSimplex ℝ Θ, ∀ ν ∈ stdSimplex ℝ Θ,
      |M.U μ t - M.U ν t| ≤ K * ∑ θ, |μ θ - ν θ|) :
    (∀ (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (a : Θ → ℝ) (γ : ℝ → Θ → ℝ),
      M.InDeltaMu0 f → M.IsMultiplier Λ → M.IsSelection f Λ γ → M.FOC f Λ γ a → M.OCC f →
        M.ComplSlack f Λ → M.SolvesR f) ∧
    (M.Assumption1 → M.Assumption2 → ∀ f : Measure ((Θ → ℝ) × ℝ), M.SolvesR f →
      ∃ Λ : Measure ℝ, M.DualOptD Λ ∧
        ∃ (a : Θ → ℝ) (γ : ℝ → Θ → ℝ), M.IsSelection f Λ γ ∧ M.FOC f Λ γ a) := by sorry

end PersuasionStopping
