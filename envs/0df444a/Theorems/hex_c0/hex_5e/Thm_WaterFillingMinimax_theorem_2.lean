-- Prove2me | Theorems.hex_c0.hex_5e.Thm_WaterFillingMinimax_theorem_2
-- name    : WaterFillingMinimax.theorem_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:49.902927+00:00
-- url     : https://prove2.me/theorems/c05eb0e2-e801-5af9-b2dc-6d9893dcf6e7
-- title:
--   Theorem 2 — deterministic/randomized separation for $f=\mathbf 1\{x(1)>1/2,\,x(2)>1/2\}$ with $n=m=q=2$
-- statement:
--   Let $n=m=q=2$ and $f(x)=\mathbf 1\{x(1)>1/2\text{ and }x(2)>1/2\}$. Then:
--   1. $f$ is Schur-concave;
--   2. there is a randomized policy $\mathcal A$ such that, for every $\alpha>0$,
--   $$\mathrm{Reg}^{\max}_{(2,2,2),\alpha,f}(\mathcal A)\le(\alpha-\tfrac12)^+<\alpha\le\mathrm{Reg}^{\max}_{(2,2,2),\alpha,f}(\mathrm{WF}).$$
--
--   Differences from the source:
--   - encoding: max_{ℓ∈Δ(E)} f(ℓ), min_{ℓ∈Δ(E)} g(ℓ), sup over E of the costs → ⨆ / ⨅ in EReal (optMax, optMin, regMax, regMin); reason: the maximum is attained at OPT(E) for Schur-monotone objectives (Fact 2); EReal avoids junk values of real sSup
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
--   - encoding: (possibly randomized) allocation policy A, E[·] over its randomness → probability space (Ω, μ) with a deterministic non-anticipating policy A ω for each ω and ω ↦ A_ω(E) measurable for every E (IsRandPolicy); E[·] is the Bochner integral; reason: a mixed policy; behavioural randomization is equivalent; measurability makes E[A(E)] defined
--   - encoding: a policy maps the current node and the history of arrivals and decisions to a feasible allocation → PolicyFn n = History n → Request n → ℝⁿ with IsPolicy: the allocation is in Δ(N, q) for every playable request after every history; reason: non-anticipating by construction; requiring feasibility also after unreachable histories loses no policy (extend it arbitrarily feasibly)
--   - encoding: offline nodes 1, 2 and f(x) = 1{x(1) > 1/2 and x(2) > 1/2} → x 0, x 1 on Fin 2 and if 1/2 < x 0 ∧ 1/2 < x 1 then 1 else 0; reason: 0-based indices; same function
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Theorem 2, p. 10

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Theorem 2** (Deterministic and Randomized Separation; Banerjee, Deo-Campo Vuong and
Kleinberg, *Water-Filling is Universally Minimax Optimal*, arXiv:2603.26893v1, Theorem 2,
p. 10). Fix `n = 2`, `m = 2`, `q = 2` and the Schur-concave objective
`f(x) = 1{x(1) > 1/2 and x(2) > 1/2}`. There is a randomized policy `A` with lower `α`-regret than
water-filling; in particular, for all `α > 0`,
`Reg^max_{(2,2,2),α,f}(A) ≤ (α - 1/2)⁺ < α ≤ Reg^max_{(2,2,2),α,f}(WF)`.

Formalization Note: offline nodes `1, 2` are `0, 1 : Fin 2`. The first conclusion is the
Schur-concavity of `f` (asserted in the statement). The policy is a randomized non-anticipating
policy on some probability space (`IsRandPolicy`); the inequalities are in `EReal`. -/
theorem theorem_2 :
    SchurConcaveOn (fun x : Fin 2 → ℝ => if 1 / 2 < x 0 ∧ 1 / 2 < x 1 then (1 : ℝ) else 0) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
      ∃ A : Ω → PolicyFn 2, IsRandPolicy μ A ∧
        ∀ α : ℝ, 0 < α →
          regMax 2 2 2 α (fun x : Fin 2 → ℝ => if 1 / 2 < x 0 ∧ 1 / 2 < x 1 then (1 : ℝ) else 0)
              μ A ≤ ((max (α - 1 / 2) 0 : ℝ) : EReal) ∧
          max (α - 1 / 2) 0 < α ∧
          (α : EReal) ≤ detRegMax 2 2 2 α
            (fun x : Fin 2 → ℝ => if 1 / 2 < x 0 ∧ 1 / 2 < x 1 then (1 : ℝ) else 0) wfPolicy := by sorry

end WaterFillingMinimax
