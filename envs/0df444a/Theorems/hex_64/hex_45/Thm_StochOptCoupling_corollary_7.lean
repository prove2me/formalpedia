-- Prove2me | Theorems.hex_64.hex_45.Thm_StochOptCoupling_corollary_7
-- name    : StochOptCoupling.corollary_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:02:20.84747+00:00
-- url     : https://prove2.me/theorems/6445ccb5-53fc-53cd-a008-6f9eff4769da
-- title:
--   Corollary 7 — Stackelberg principals under min-closure: leader value = max_M ∫ (w_A + w⋆_B) dµ, and a characterization of the leader-optimal equilibria
-- statement:
--   Let $X$ be compact Polish and $C$ a min-closed cone satisfying the standing assumptions of Section 2. Let $f$ be bounded upper semicontinuous, $M\subseteq\Delta(X)$ compact and convex, $w_A,w_B$ continuous, and $W(\mu,\nu)=\int w_A\,d\mu+\int w_B\,d\nu$. The leader value of every leader-optimal equilibrium is $\max_{\mu\in M}\int(w_A+w^\star_B)\,d\mu$ (Modified Objective). Moreover, $(\mu,\nu)$ is a leader-optimal equilibrium iff (i) $\mu\in M$ maximizes (Modified Objective) over $M$, and (ii) $\nu=P*\mu$ for a measurable Markov kernel $P$ with $P(\cdot\mid x)\in P^\star_B(x)$ for $\mu$-a.e. $x$.
--
--   Differences from the source:
--   - encoding: Δ(X) with the weak-* topology; measurable Markov kernels P, P∗µ and P∗δ_x → ProbabilityMeasure X with Mathlib's topology of weak convergence; ProbabilityTheory.Kernel X X with IsMarkovKernel, P ∘ₘ µ and P x; reason: on a compact Polish space these are the same objects (P∗δ_x = P(·|x))
--   - encoding: C a convex cone of bounded usc functions with (i)-(iv) of Section 2 (p. 11, footnotes 6-7) → IsTestCone C; (iv) asks the pointwise limit of the decreasing sequence to be a bounded function; reason: for a decreasing sequence from a bounded member, a bounded limit is the same as a uniform bound
--   - reading: the setting of Section 5.1 (C min-closed, f, M compact convex, W linear) → f bounded usc, M compact and mixture-convex, w_A, w_B continuous; reason: Section 5.1, pp. 41-42
--   - encoding: max over µ ∈ M; w⋆_B(x) = max over X⋆_f(δ_x) → sSup of the modified objective over M; sSup over X⋆_f(δ_x); reason: the maxima are attained (compact sets, usc integrands), so max = sup
-- source:
--   Frank Yang and Kai Hao Yang, Stochastic Optimization and Coupling, arXiv:2603.11448v1, Corollary 7, p. 42 (PDF 42)

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt
import Definitions.hex_33.hex_29.Def_StochOptCoupling_Stackelberg

open MeasureTheory ProbabilityTheory

namespace StochOptCoupling

/-- **Corollary 7** (arXiv:2603.11448v1, Corollary 7, p. 42). Let `C` be min-closed, `f` bounded upper
semicontinuous, `M ⊆ Δ(X)` compact and convex, and `W(μ, ν) = ∫ w_A dμ + ∫ w_B dν` with continuous
`w_A, w_B`. The leader value of every leader-optimal equilibrium is
`max_{μ ∈ M} ∫ (w_A + w⋆_B) dμ` (Modified Objective). Moreover, `(μ, ν)` is a leader-optimal
equilibrium iff (i) `μ` maximizes (Modified Objective) over `M` and (ii) `ν = P ∗ μ` for a measurable
Markov kernel `P` with `P(·|x) ∈ P⋆_B(x)` for `μ`-a.e. `x`. -/
theorem corollary_7 {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (hmin : MinClosed C) (f : X → ℝ) (hf : IsBddUSC f) (M : Set (ProbabilityMeasure X))
    (hMc : IsCompact M) (hMconv : MixConvex IsMix M) (wA wB : C(X, ℝ)) :
    (∀ p, IsLeaderOptimal C f M (linearLeaderObjective wA wB) p →
      linearLeaderObjective wA wB p = sSup (modifiedObjective C f wA wB '' M)) ∧
    ∀ μ ν : ProbabilityMeasure X,
      IsLeaderOptimal C f M (linearLeaderObjective wA wB) (μ, ν) ↔
        ((μ ∈ M ∧ ∀ μ' ∈ M, modifiedObjective C f wA wB μ' ≤ modifiedObjective C f wA wB μ) ∧
          ∃ P : Kernel X X, IsMarkovKernel P ∧ (ν : Measure X) = P ∘ₘ (μ : Measure X) ∧
            ∀ᵐ x ∂(μ : Measure X), ∃ η ∈ PStarB C f wB x, (η : Measure X) = P x) := by sorry

end StochOptCoupling
