-- Prove2me | Theorems.hex_8e.hex_8a.Thm_QReverseShannon_lemma_6
-- name    : QReverseShannon.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:18.8179+00:00
-- url     : https://prove2.me/theorems/8e8a73f3-5d21-5700-a45c-bfec7954ae31
-- title:
--   Lemma 6 — $\max(0,\Delta_\varepsilon(\rho))$ as a minimum over nearby states
-- statement:
--   For a state $\rho$ and $0\le\varepsilon<1$, $\max(0,\Delta_\varepsilon(\rho))=\min\{\Delta_0(\sigma):\tfrac12\|\rho-\sigma\|_1\le\varepsilon,\ \sigma\ge0,\ \mathrm{Tr}\,\sigma=1\}$, and the minimum is attained.
--
--   Differences from the source:
--   - encoding: ε (unrestricted in (36)) → 0 ≤ ε < 1; reason: for ε ≥ 1 the set defining Δ_ε contains σ = 0, where Δ = log rank + log‖σ‖_∞ is undefined; ε < 0 makes both sides undefined (empty sets); the paper uses ε ≤ 1/16
--   - reading: Δ_0(σ) for a normalized σ → Δ(σ) = log₂ rank σ + log₂ ‖σ‖_∞; reason: 0 ≤ σ' ≤ σ and Tr σ' ≥ 1 = Tr σ force σ' = σ, so Δ_0(σ) = Δ(σ) (the appendix proof uses Δ_0 this way)
--   - encoding: min on the left (Δ_ε) and on the right → sInf for Δ_ε; IsLeast (attained minimum) on the right; reason: the left minimum is the infimum of a set bounded below; the right minimum's attainment is part of the claim
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Lemma 6, p. 12 (proof p. 34)

import Definitions.hex_b5.hex_77.Def_QReverseShannon_Spread

/-!
Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5, Lemma 6, p. 12 (proved in the appendix,
p. 34): "`max(0, Δ_ε(ρ)) = min{Δ₀(σ) : (1/2)‖ρ − σ‖₁ ≤ ε, 0 ≤ σ, Tr σ = 1}` (36)."
-/

namespace QReverseShannon

open WildeQIT

/-- **Lemma 6.** For a state `ρ` and `0 ≤ ε < 1`, `max(0, Δ_ε(ρ))` is the minimum of the spread
`Δ₀(σ) = Δ(σ)` over states `σ` with `(1/2)‖ρ − σ‖₁ ≤ ε` (the minimum is attained). -/
theorem lemma_6 {X : Type} [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ)
    (hρ : IsDensityOperator ρ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    IsLeast {v : ℝ | ∃ σ : Matrix X X ℂ, IsDensityOperator σ ∧ (1 / 2) * traceNorm (ρ - σ) ≤ ε ∧
      v = Delta σ} (max 0 (DeltaEps ρ ε)) := by sorry

end QReverseShannon
