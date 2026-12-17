-- Prove2me | Theorems.hex_d1.hex_4d.Thm_WSSRobust_corollary_24
-- name    : WSSRobust.corollary_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:51:00.187708+00:00
-- url     : https://prove2.me/theorems/d14dd0c9-03cb-548a-9ab5-689498c1fb3c
-- title:
--   Corollary 24 (unbiased noise costs nothing on average): $\mathbb E_{\rm noise}[P(\lambda;\otimes\rho_i)]=P(\lambda;\rho^{\otimes n})$
-- statement:
--   Let $n\ge1$ and $\rho$ a state. Under unbiased random product noise, i.e. independent random states $\rho_i$ with $\mathbb E_{\rm noise}[\rho_i]=\rho$ for every $i$, the averaged outcome law is the noiseless one:
--
--   - $\mathbb E_{\rm noise}[P(\lambda;\rho_1\otimes\cdots\otimes\rho_n)]=P(\lambda;\rho^{\otimes n})$ for every $\lambda$;
--   - hence $\mathbb E_{\rm noise}\mathbb E_{\rm meas}[\tfrac12\|\hat p-p\|_1]=\mathbb E^{\rho^{\otimes n}}_{\rm meas}[\tfrac12\|\lambda/n-p\|_1]\le\eta(n,d)$.
--
--   Differences from the source:
--   - encoding: mutually independent random channels E_i, admissible almost surely → mutually independent random states ρ_i = E_i(ρ) (measurable, and states almost surely); reason: the statements depend on the channels only through ρ_i, and every family of random states is realised by replacement channels
--   - encoding: random product error channel (admissible a.s. for the budget ε of §4.7) → no budget assumed; reason: ε plays no role in the statement and every state satisfies T(ρ_i, ρ) ≤ 1, so the union over ε of the source's classes is the Lean class
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Corollary 24, p. 15

import Mathlib
import Definitions.hex_b7.hex_82.Def_WSSRobust_RandomNoise
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix ENNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Corollary 24 (Unbiased noise costs nothing on average), arXiv:2610.03582v3, p. 15. Under
unbiased random product noise (`E_noise[ρ_i] = ρ` for every `i`) the marginal outcome law is the
noiseless one, `E_noise[P(λ; ρ_1 ⊗ ⋯ ⊗ ρ_n)] = P(λ; ρ^{⊗n})` for every `λ`, and hence
`E_noise E_meas[½‖p̂ − p‖₁] = E^{ρ^{⊗n}}_meas[½‖λ/n − p‖₁] ≤ η(n, d)`. -/
theorem corollary_24 {d n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρs : Fin n → Ω → Fin d → Fin d → ℂ)
    (hin : IsRandomProductInput P ρs) (hunb : IsUnbiased P ρs ρ) :
    (∀ lam : Partition d n,
      ∫ ω, outcomeProb (realizedInput ρs ω) lam ∂P = outcomeProb (piKron n ρ) lam) ∧
    jointExp P ρs (loss (spec ρ)) = expMeas (piKron n ρ) (loss (spec ρ)) ∧
    expMeas (piKron n ρ) (loss (spec ρ)) ≤ eta n d := by sorry

end WSSRobust
