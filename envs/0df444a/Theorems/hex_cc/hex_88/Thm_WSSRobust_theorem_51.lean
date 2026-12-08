-- Prove2me | Theorems.hex_cc.hex_88.Thm_WSSRobust_theorem_51
-- name    : WSSRobust.theorem_51
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:08.638047+00:00
-- url     : https://prove2.me/theorems/cc889b16-2a61-501c-bbae-54418d2ddfe3
-- title:
--   Theorem 51 (concentration of the conditional centre): $\operatorname{Var}_{\rm noise}(\hat\mu_j)\le2\varepsilon^2/n$ and a sub-Gaussian tail
-- statement:
--   Let $n\ge1$, $\rho$ a state and $\varepsilon\ge0$, and consider randomly drawn admissible product noise: independent random states $\rho_i$ with $T(\rho_i,\rho)\le\varepsilon$ almost surely. Let $\hat\mu_j=\operatorname{Tr}[O_{\lambda_j/n}(\rho_1\otimes\cdots\otimes\rho_n)]$ be the conditional centre. Then:
--
--   - $\operatorname{Var}_{\rm noise}(\hat\mu_j)\le2\varepsilon^2/n$ for each $j\in[d]$;
--   - $\mathbb E_{\rm noise}\|\hat\mu-\mathbb E_{\rm noise}\hat\mu\|_2^2\le2d\varepsilon^2/n$;
--   - for every $\gamma\in(0,1)$, with probability at least $1-\gamma$ over the noise, $\|\hat\mu-\mathbb E_{\rm noise}\hat\mu\|_2\le\sqrt{2d/\gamma}\,\varepsilon/\sqrt n$;
--   - for every $s>0$, $\Pr_{\rm noise}[|\hat\mu_j-\mathbb E_{\rm noise}\hat\mu_j|>s]\le2\exp(-ns^2/(2\varepsilon^2))$ (eq. (60)).
--
--   At $\varepsilon=0$ the exponent is $-\infty$ and the last bound reads $\Pr_{\rm noise}[|\hat\mu_j-\mathbb E_{\rm noise}\hat\mu_j|>s]=0$; this case is stated as a separate conjunct, since Lean's $x/0=0$ turns the displayed term into $2$.
--
--   Differences from the source:
--   - encoding: mutually independent random channels E_i, admissible almost surely → mutually independent random states ρ_i = E_i(ρ) (measurable, states and admissible almost surely); reason: the statements depend on the channels only through ρ_i, and every family of random states is realised by replacement channels
--   - encoding: Var_noise(µ̂_j), E_noise → explicit Bochner integrals ∫(µ̂_j − ∫µ̂_j)²; reason: µ̂_j is measurable and bounded, so these are the variance and expectation
--   - encoding: 2 exp(−ns²/(2ε²)) at ε = 0 (exponent −∞, bound 0) → the displayed term evaluates to 2 via Lean's x/0 = 0, and a separate conjunct states Pr_noise[|µ̂_j − E µ̂_j| > s] = 0 when ε = 0; reason: the source does not exclude ε = 0, and the extra conjunct keeps its value exp(−∞) = 0 there
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Theorem 51, p. 26

import Mathlib
import Definitions.hex_b7.hex_82.Def_WSSRobust_RandomNoise
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Theorem 51 (Concentration of the conditional centre), arXiv:2610.03582v3, p. 26, eq. (60).
Under randomly drawn admissible product noise (independent random states `ρ_i` with
`T(ρ_i, ρ) ≤ ε` almost surely), with `µ̂_j = Tr[O_{λ_j/n}(ρ_1 ⊗ ⋯ ⊗ ρ_n)]`: for each `j ∈ [d]`,
`Var_noise(µ̂_j) ≤ 2ε²/n`; hence `E_noise‖µ̂ − E_noise µ̂‖₂² ≤ 2dε²/n`; for every `γ ∈ (0, 1)`,
with probability at least `1 − γ` over the noise, `‖µ̂ − E_noise µ̂‖₂ ≤ √(2d/γ) ε/√n`; and for
every `s > 0`, `Pr_noise[|µ̂_j − E_noise µ̂_j| > s] ≤ 2 exp(−ns²/(2ε²))`. At `ε = 0` the exponent
`−ns²/(2ε²)` is `−∞` and the bound reads `Pr_noise[…] = 0`; Lean's `x / 0 = 0` turns the displayed
term into the trivial bound `2`, so the `ε = 0` case is stated as a separate conjunct. -/
theorem theorem_51 {d n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) (ε : ℝ) (hε : 0 ≤ ε) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρs : Fin n → Ω → Fin d → Fin d → ℂ)
    (hnoise : IsAdmissibleRandomNoise P ρs ρ ε) :
    (∀ j : Fin d,
      ∫ ω, (conditionalCentre ρs ω j - ∫ ω', conditionalCentre ρs ω' j ∂P) ^ 2 ∂P ≤
        2 * ε ^ 2 / n) ∧
    ∫ ω, ∑ j, (conditionalCentre ρs ω j - ∫ ω', conditionalCentre ρs ω' j ∂P) ^ 2 ∂P ≤
      2 * d * ε ^ 2 / n ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 →
      ENNReal.ofReal (1 - γ) ≤
        P {ω | Real.sqrt (∑ j, (conditionalCentre ρs ω j -
            ∫ ω', conditionalCentre ρs ω' j ∂P) ^ 2) ≤
          Real.sqrt (2 * d / γ) * ε / Real.sqrt n}) ∧
    (∀ (j : Fin d) (s : ℝ), 0 < s →
      P {ω | s < |conditionalCentre ρs ω j - ∫ ω', conditionalCentre ρs ω' j ∂P|} ≤
        ENNReal.ofReal (2 * Real.exp (-(n * s ^ 2) / (2 * ε ^ 2)))) ∧
    (ε = 0 → ∀ (j : Fin d) (s : ℝ), 0 < s →
      P {ω | s < |conditionalCentre ρs ω j - ∫ ω', conditionalCentre ρs ω' j ∂P|} = 0) := by sorry

end WSSRobust
