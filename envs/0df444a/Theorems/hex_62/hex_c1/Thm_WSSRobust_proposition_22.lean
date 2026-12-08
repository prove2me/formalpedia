-- Prove2me | Theorems.hex_62.hex_c1.Thm_WSSRobust_proposition_22
-- name    : WSSRobust.proposition_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:46:43.477452+00:00
-- url     : https://prove2.me/theorems/62c15d1b-47fb-5f5f-bcba-817fd7db4f45
-- title:
--   Proposition 22 (randomised error channels gain nothing): random admissible product noise and deterministic $\mathcal C^\otimes_\varepsilon$ give the same values
-- statement:
--   Let $n\ge1$, $\rho$ a state, $\varepsilon\ge0$ and $f$ a real function of the outcome. The supremum of $\mathbb E_{\rm noise}\mathbb E_{\rm meas}[f(\lambda)]$ over all laws of mutually independent random channels, admissible almost surely, equals $\sup_{E\in\mathcal C^\otimes_\varepsilon}\mathbb E^{E(\rho^{\otimes n})}_{\rm meas}[f(\lambda)]$. Precisely:
--
--   - every random admissible product noise has the value of some deterministic $E\in\mathcal C^\otimes_\varepsilon$;
--   - every deterministic $E\in\mathcal C^\otimes_\varepsilon$ is a degenerate random noise, on any probability space, with the same value.
--
--   In particular, Theorem 15 holds for the joint expectation under random noise: $\mathbb E_{\rm noise}\mathbb E_{\rm meas}[\tfrac12\|\hat p-p\|_1]\le\varepsilon+\eta(n,d)$.
--
--   Differences from the source:
--   - generalization: sup over random laws = sup over C⊗_ε → the two sets of values coincide: each random value is a deterministic value and each deterministic value is a random value (on every probability space); reason: equal value sets have equal suprema, so this specializes to the source's identity
--   - encoding: mutually independent random channels E_i, admissible almost surely → mutually independent random states ρ_i = E_i(ρ) (measurable, states and admissible almost surely); reason: the statements depend on the channels only through ρ_i, and every family of random states is realised by replacement channels
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Proposition 22, p. 14

import Mathlib
import Definitions.hex_b7.hex_82.Def_WSSRobust_RandomNoise
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Proposition 22 (Randomised error channels gain nothing), arXiv:2610.03582v3, p. 14. For every
real function `f` of the outcome and `ε ≥ 0`: every law of mutually independent random copies
`ρ_i = E_i(ρ)` that are admissible almost surely has joint expectation
`E_noise E_meas[f(λ)]` equal to `E^{E(ρ^{⊗n})}_meas[f(λ)]` for some deterministic `E ∈ C⊗_ε`, and
every deterministic `E ∈ C⊗_ε` is a (degenerate) random noise with the same value; so the two
suprema coincide. In particular Theorem 15 holds for `E_noise E_meas` under randomly drawn
admissible product noise. -/
theorem proposition_22 {d n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) (ε : ℝ) (hε : 0 ≤ ε) (f : Partition d n → ℝ) :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ρs : Fin n → Ω → Fin d → Fin d → ℂ), IsAdmissibleRandomNoise P ρs ρ ε →
      ∃ Φ : Fin n → Superop (Fin d) (Fin d), (∀ i, IsAdmissibleChannel ρ ε (Φ i)) ∧
        jointExp P ρs f = expMeas (channelOutput Φ ρ) f) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Φ : Fin n → Superop (Fin d) (Fin d)), (∀ i, IsAdmissibleChannel ρ ε (Φ i)) →
      ∃ ρs : Fin n → Ω → Fin d → Fin d → ℂ, IsAdmissibleRandomNoise P ρs ρ ε ∧
        jointExp P ρs f = expMeas (channelOutput Φ ρ) f) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ρs : Fin n → Ω → Fin d → Fin d → ℂ), IsAdmissibleRandomNoise P ρs ρ ε →
      jointExp P ρs (loss (spec ρ)) ≤ ε + eta n d) := by sorry

end WSSRobust
