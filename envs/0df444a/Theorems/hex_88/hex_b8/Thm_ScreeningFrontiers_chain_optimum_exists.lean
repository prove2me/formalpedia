-- Prove2me | Theorems.hex_88.hex_b8.Thm_ScreeningFrontiers_chain_optimum_exists
-- name    : ScreeningFrontiers.chain_optimum_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:07.317912+00:00
-- url     : https://prove2.me/theorems/88b890c0-3405-5926-8673-16cf0dc7a279
-- title:
--   Existence of an optimal mechanism on a compact chain
-- statement:
--   Let $T \subseteq \mathbb R$ be compact, $\mu$ a type distribution on $T$, and $\lambda$ a redistributive welfare weight: continuous, nonnegative and nonincreasing on $T$, with $\mathbb E_\mu[\lambda] \le 1$. Let $Y$ be a nonempty compact set of allocations and $\psi$ a continuous ranking that is injective on $Y$. Assume:
--
--   1. $v$ is continuous on $Y \times T$ and $v(y, \cdot)$ is nondecreasing on $T$;
--   2. $v$ has strictly increasing differences along $\psi$: if $\psi(y) < \psi(y')$ and $t < t'$ then $v(y',t) - v(y,t) < v(y',t') - v(y,t')$.
--
--   Then some IC and IR mechanism with allocations in $Y$ maximizes the objective
--   $$\mathbb E_\mu\bigl[\lambda(t)\,(v(x(t),t) - p(t)) + p(t)\bigr]$$
--   among all IC and IR mechanisms with allocations in $Y$.
--
--   The proof normalizes the lowest type's utility to zero, which bounds payments uniformly. It then applies Helly's selection theorem to a maximizing sequence of monotone allocation rules and indirect utilities, and passes to the limit by dominated convergence.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, completion of the proof of Theorem 1, Appendix A.1.5, pp. 57–58; payment bounds from Appendix A.1.3, pp. 54–55

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Existence of an optimal mechanism on a chain** (arXiv:2602.20087v2, completion of the proof
of Theorem 1, pp. 57–58, and Lemma 7 of Yang 2025a). Let `Y` be a nonempty compact set of
allocations, ranked injectively by a continuous `ψ`, such that `v` is continuous on `Y × T`,
nondecreasing in the type, and has strictly increasing differences along `ψ`. Then for every type
distribution on the compact type set `T` and every redistributive welfare weight there is an IC and
IR mechanism with allocations in `Y` that maximizes the objective among all such mechanisms. -/
theorem chain_optimum_exists {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.MetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
    (T : Set ℝ) (hT : IsCompact T) (μ : Measure ℝ) (hμ : IsTypeDistribution T μ)
    (lam : ℝ → ℝ) (hlam : IsRedistributive T μ lam)
    (v : α → ℝ → ℝ) (Y : Set α) (hY : IsCompact Y) (hYne : Y.Nonempty)
    (hv : ContinuousOn (fun z : α × ℝ => v z.1 z.2) (Y ×ˢ T))
    (hmono : ∀ y ∈ Y, MonotoneOn (v y) T)
    (ψ : α → ℝ) (hψ : ContinuousOn ψ Y) (hψinj : InjOn ψ Y)
    (hsid : ∀ y ∈ Y, ∀ y' ∈ Y, ψ y < ψ y' → ∀ t ∈ T, ∀ t' ∈ T, t < t' →
      v y' t - v y t < v y' t' - v y t') :
    ∃ m : Mech α, Feasible v T Y μ m ∧
      ∀ m' : Mech α, Feasible v T Y μ m' → objective v μ lam m' ≤ objective v μ lam m := by sorry

end ScreeningFrontiers
