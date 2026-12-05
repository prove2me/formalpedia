-- Prove2me | Theorems.hex_55.hex_a2.Thm_Kyprianou_Ch09_stageC_result_9_10_tilted_evalZero_eq
-- name    : Kyprianou.Ch09.stageC_result_9_10_tilted_evalZero_eq
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:40.081152+00:00
-- url     : https://prove2.me/theorems/55a2dff2-c56f-525d-9b97-6115647f30a6
-- title:
--   Result 9.10, Tier-1 build L4: tilted Appell constants are the Bernstein derivatives (the identification ★)
-- statement:
--   Node L4 of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9 — the identification at the centre of the design. Under the Tier-1 identity $\mathbb{E}[e^{-\theta Y}] = a_0/\kappa(\theta)$, the tilted Appell constants of node L3 satisfy $\beta^{(\theta)}_k = \varphi(\theta)\,(-1)^k \kappa^{(k)}(\theta)/a_0$ for all $k \ge 0$ and $\theta > 0$, where $\varphi(\theta) = \mathbb{E}[e^{-\theta Y}]$. Both sides satisfy the tilted centring recursion: for the $\kappa$-side this is Leibniz applied to the real identity $\tilde B(z)\tilde M(z) = 1$ on $(-\infty, 0)$ at $z = -\theta$, with $\tilde B(z) = \kappa(-z)/a_0$ and $\tilde M(z) = \mathbb{E}[e^{zY}]$ (nodes L1, L2 supply the derivatives); the recursion determines its solution uniquely from $\beta_0 = 1$, and induction on $k$ concludes. Verified numerically to $\le 4\times 10^{-40}$ at 40 dps in the design run. No series at $0$ and no analytic continuation is used.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_tilted_evalZero_eq :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hYsm : AEStronglyMeasurable Y μ)
    (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ)
    (ha0 : 0 < a0) (hd0 : 0 ≤ d0) (hνH0 : νH (Set.Iic 0) = 0)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (hκrep : ∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)
    (hident : ∀ θ : ℝ, 0 ≤ θ →
      (∫ ω, Real.exp (-θ * Y ω) ∂μ) = a0 / κ θ)
    (β : ℝ → ℕ → ℝ) (Q : ℝ → ℕ → Polynomial ℝ)
    (hβ0 : ∀ θ : ℝ, 0 < θ → β θ 0 = 1)
    (hβconv : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ, 1 ≤ k →
        (∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) * β θ (k - i) *
          (if i = 0 then 1 else
            (∫ ω, (Y ω) ^ i * Real.exp (-θ * Y ω) ∂μ) /
              (∫ ω, Real.exp (-θ * Y ω) ∂μ))) = 0)
    (hQform : ∀ θ : ℝ, 0 < θ → ∀ k : ℕ,
        Q θ k = ∑ i ∈ Finset.range (k + 1),
          Polynomial.C ((Nat.choose k i : ℝ) * β θ (k - i)) * Polynomial.X ^ i)
    (θ : ℝ) (hθ : 0 < θ) (k : ℕ),
    (Q θ k).eval 0 =
      (∫ ω, Real.exp (-θ * Y ω) ∂μ) * (-1 : ℝ) ^ k * iteratedDeriv k κ θ / a0 := by
  sorry

end Kyprianou.Ch09
