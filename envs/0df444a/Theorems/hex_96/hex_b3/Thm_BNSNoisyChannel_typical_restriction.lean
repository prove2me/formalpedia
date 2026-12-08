-- Prove2me | Theorems.hex_96.hex_b3.Thm_BNSNoisyChannel_typical_restriction
-- name    : BNSNoisyChannel.typical_restriction
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:10.567116+00:00
-- url     : https://prove2.me/theorems/96b384a9-22aa-5112-aafd-063108ba0138
-- title:
--   Eq. (10.7) — $|F_e(\rho_T,\mathcal E)-F_e(\sigma,\mathcal E)|\le4\delta/(1-\delta)^2$ for the restriction to a commuting projector
-- statement:
--   Let $\sigma$ be a density operator, $\Lambda$ an orthogonal projector commuting with $\sigma$, and $\delta\in[0,1)$ with $\operatorname{tr}\big((I-\Lambda)\sigma(I-\Lambda)\big)\le\delta$ (10.5). Put $\sigma_T=\Lambda\sigma\Lambda/\operatorname{tr}(\Lambda\sigma\Lambda)$ (10.6). Then for every trace-preserving operation $\mathcal E$,
--   $$|F_e(\sigma_T,\mathcal E)-F_e(\sigma,\mathcal E)|\le\frac{4\delta}{(1-\delta)^2}.$$
--
--   Differences from the source:
--   - generalization: sigma = rho_s^{tensor n}, Lambda its typical projector, 'any positive delta' with (10.5) → any density sigma, any orthogonal projector Lambda commuting with sigma, any delta in [0, 1) with tr((I − Lambda) sigma (I − Lambda)) <= delta; reason: the typical projector is a spectral projector of rho_s^{tensor n}, so it commutes with it; the bound is derived from (6.14) using only commutation and the tail bound
--   - encoding: Lambda-bar, the projector onto the orthogonal subspace → I − Lambda; reason: same operator
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Eq. (10.7): entanglement fidelity of the typical restriction (Sec. X A), p. 19

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. X A, Eq. (10.7), p. 19: let `σ` be a density operator, `Λ` an orthogonal projector commuting
with `σ` (the typical projector of `ρ_s^{⊗n}` is one), and `δ ∈ [0, 1)` with
`tr((I − Λ) σ (I − Λ)) ≤ δ` (10.5). With `σ_T = Λ σ Λ / tr(Λ σ Λ)` (10.6), for every trace-preserving
operation `E`, `|F_e(σ_T, E) − F_e(σ, E)| ≤ 4δ / (1 − δ)²`. -/
theorem typical_restriction {a : Type} [Fintype a] [DecidableEq a] (σ Λ : Matrix a a ℂ)
    (hσ : IsDensity σ) (hΛ : Λᴴ = Λ ∧ Λ * Λ = Λ) (hcomm : Λ * σ = σ * Λ) (δ : ℝ) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) (htail : ((1 - Λ) * σ * (1 - Λ)).trace.re ≤ δ) (E : Op a a) (hE : IsChannel E) :
    |entFidelity (normalize (Λ * σ * Λ)) E - entFidelity σ E| ≤ 4 * δ / (1 - δ) ^ 2 := by sorry

end BNSNoisyChannel
