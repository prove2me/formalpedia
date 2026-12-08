-- Prove2me | Theorems.hex_90.hex_aa.Thm_AmortChanDiv_lemma_26
-- name    : AmortChanDiv.lemma_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:24.517618+00:00
-- url     : https://prove2.me/theorems/90aa65e2-76c0-55b8-8031-f174a07e1b13
-- title:
--   Lemma 26 — amortization collapse of $D_\alpha$ ($\alpha\in[0,2]$) and $\widetilde D_\alpha$ ($\alpha\ge1/2$) for cq channels
-- statement:
--   For classical-quantum channels (164)-(165): $D^{\mathcal A}_\alpha(N\|M)=\max_xD_\alpha(\nu^x\|\mu^x)$ for every $\alpha\in[0,2]$ (181), and $\widetilde D^{\mathcal A}_\alpha(N\|M)=\max_x\widetilde D_\alpha(\nu^x\|\mu^x)$ for every $\alpha\ge1/2$ (182).
--
--   Differences from the source:
--   - encoding: classical-quantum channels (164)-(165) with states ν^x, μ^x and orthonormal basis {|x⟩} → cqChannel ν, cqChannel μ : MatrixMap x b ℂ for families ν, μ of density matrices on a nonempty finite type x; reason: computational basis of ℂ^X; the same channels
--   - encoding: max_x over the finite alphabet X → ⨆ x over a nonempty finite type; reason: a supremum of finitely many values is their maximum
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 26, p. 32

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Lemma 26** (p. 32). For classical-quantum channels (164)-(165),
`D^A_α(N‖M) = max_x D_α(ν^x‖μ^x)` for `α ∈ [0,2]` (181) and
`D̃^A_α(N‖M) = max_x D̃_α(ν^x‖μ^x)` for `α ≥ 1/2` (182). -/
theorem lemma_26 {x : Type} [Fintype x] [DecidableEq x] [Nonempty x]
    (ν μ : x → Matrix b b ℂ) (hν : ∀ i, IsDensity (ν i)) (hμ : ∀ i, IsDensity (μ i)) :
    (∀ α : ℝ, 0 ≤ α → α ≤ 2 → amortD (petzF α) (cqChannel ν) (cqChannel μ) = ⨆ i, petz α (ν i) (μ i)) ∧
    (∀ α : ℝ, 1 / 2 ≤ α →
      amortD (sandF α) (cqChannel ν) (cqChannel μ) = ⨆ i, sandwiched α (ν i) (μ i)) := by sorry

end AmortChanDiv
