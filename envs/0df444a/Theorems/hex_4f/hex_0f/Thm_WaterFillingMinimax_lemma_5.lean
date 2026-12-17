-- Prove2me | Theorems.hex_4f.hex_0f.Thm_WaterFillingMinimax_lemma_5
-- name    : WaterFillingMinimax.lemma_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T19:21:49.721582+00:00
-- url     : https://prove2.me/theorems/4f0fa35f-1e0e-55c1-931a-c85d170063e9
-- title:
--   Lemma 5 — Nash social welfare: water-filling is minimax optimal, $\mathrm{CR}=(1/n!)^{1/n}$ and $n\cdot\mathrm{CR}\to e$
-- statement:
--   1. For every $n\ge1$, water-filling achieves the minimax optimal competitive ratio for maximizing $\mathrm{NSW}(\ell)=(\prod_i\ell(i))^{1/n}$: $\mathrm{CR}^{\max}_{n,\mathrm{NSW}}(\mathcal A)\le\mathrm{CR}^{\max}_{n,\mathrm{NSW}}(\mathrm{WF})$ for every randomized policy $\mathcal A$.
--   2. For every $n\ge1$, $\mathrm{CR}^{\max}_{n,\mathrm{NSW}}(\mathrm{WF})=(1/n!)^{1/n}$.
--   3. $\lim_{n\to\infty}n\cdot\mathrm{CR}^{\max}_{n,\mathrm{NSW}}(\mathrm{WF})=e$.
--
--   Differences from the source:
--   - reading: water-filling achieves the minimax optimal competitive ratio → CR(A) ≤ CR(WF) (max) / CR(WF) ≤ CR(A) (min) for every randomized policy A against the oblivious adversary; reason: the paper derives the clause from Corollary 2 (oblivious, randomized policies), p. 35-39
--   - encoding: CR^max_{n,f}(A) = largest α with Reg^max_{(n,:,:),α,f}(A) ≤ 0 (CR^min: smallest α with Reg^min ≤ 0) → crMax = sSup, crMin = sInf in EReal of {α > 0 | Reg ≤ 0}; reason: the paper's largest/smallest α as sup/inf (it need not be attained); EReal so an empty set is ⊥ (max) or ⊤ (min) instead of a real junk 0
--   - encoding: n ∈ ℕ → 1 ≤ n; reason: the paper's ℕ starts at 1 (for n = 0 there is no request sequence and no ratio)
--   - encoding: randomized policies on any probability space → seed space Ω : Type u for a universe u; reason: Lean universe bookkeeping; same policies
--   - encoding: Reg of a deterministic policy (WF) → detRegMax/detRegMin: the randomized regret on the one-point space Unit with the Dirac measure; reason: a deterministic policy is the randomized policy with a trivial seed space
--   - encoding: the limit of real numbers → Filter.Tendsto in EReal of (n : EReal) · CR; reason: CR is EReal-valued; the values are finite by clause 2
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, Lemma 5, p. 35

import Mathlib
import Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret

universe u

open Finset MeasureTheory RetailVariety.Fashion

namespace WaterFillingMinimax

/-- **Lemma 5** (NSW Competitive Ratio; Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is
Universally Minimax Optimal*, arXiv:2603.26893v1, Lemma 5, p. 35). For any number of offline
nodes `n`, water-filling achieves the minimax optimal competitive ratio for Nash Social Welfare
`NSW(ℓ) = (Π_i ℓ(i))^{1/n}` maximization, `CR^max_{n,NSW}(WF) = (1/n!)^{1/n}`, and
`lim_{n → ∞} n · CR^max_{n,NSW}(WF) = e`.

Formalization Note: `n ≥ 1` (the paper's `n ∈ ℕ`; for `n = 0` there is no request sequence).
"Minimax optimal" is `CR^max_{n,NSW}(A) ≤ CR^max_{n,NSW}(WF)` for every randomized policy `A`
against the oblivious adversary. `CR^max` is the supremum, in `EReal`, of the `α > 0` with
`Reg^max_{(n,:,:),α,NSW} ≤ 0`; the limit is taken in `EReal`. -/
theorem lemma_5 :
    (∀ n : ℕ, 1 ≤ n →
      (∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
          (A : Ω → PolicyFn n), IsRandPolicy μ A →
          crMax n (nsw n) μ A ≤ detCrMax n (nsw n) wfPolicy) ∧
      detCrMax n (nsw n) wfPolicy = (((1 / (n.factorial : ℝ)) ^ (1 / (n : ℝ)) : ℝ) : EReal)) ∧
    Filter.Tendsto (fun n : ℕ => (n : EReal) * detCrMax n (nsw n) wfPolicy) Filter.atTop
      (nhds ((Real.exp 1 : ℝ) : EReal)) := by sorry

end WaterFillingMinimax
