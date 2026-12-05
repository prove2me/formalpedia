-- Prove2me | Theorems.hex_75.hex_a6.Thm_Kyprianou_Ch09_stageC_result_9_10_tilted_evalZero_tendsto
-- name    : Kyprianou.Ch09.stageC_result_9_10_tilted_evalZero_tendsto
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:39.755742+00:00
-- url     : https://prove2.me/theorems/75a610e2-838f-5961-b82f-2fa488f6ae8c
-- title:
--   Result 9.10, Tier-1 build L5: tilted Appell constants converge to the untilted ones as θ → 0⁺
-- statement:
--   Node L5 of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9. The tilted Appell constants converge to the untilted ones along $\theta_m = 1/(m+1)$: the tilted moments $\tilde v_i(\theta_m) \to v_i = \mathbb{E}[Y^i]$ by monotone convergence ($Y^i e^{-\theta_m Y} \uparrow Y^i$, finiteness from node L6 applied to the family itself) and $\varphi(\theta_m) \to 1$, and each $\beta_k$ is one fixed polynomial in the first $k$ moments — the same polynomial on both sides, since the tilted and untilted constants obey the same recursion — so continuity of the recursion in its moment inputs, by induction on $k$, gives $\beta^{(\theta_m)}_k \to (Q_k)(0)$ for $k \le n$. This is the transport that carries the tilted sign conclusion to tilt $0$; it is not a Taylor expansion and not the single-crossing machine.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_tilted_evalZero_tendsto :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hQ : B1.AppellPolynomialFamily μ Y n Q)
    (β : ℝ → ℕ → ℝ)
    (hβ0 : ∀ θ : ℝ, 0 < θ → β θ 0 = 1)
    (hβconv : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 1 ≤ k →
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * β θ (k - i) *
          (if i = 0 then 1 else
            (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) /
              (∫ ω, Real.exp (-θ * Y ω) ∂μ))) = 0),
    ∀ k : ℕ, k ≤ n →
      Filter.Tendsto (fun m : ℕ => β (1 / ((m : ℝ) + 1)) k) Filter.atTop
        (nhds ((Q k).eval 0)) := by
  sorry

end Kyprianou.Ch09
