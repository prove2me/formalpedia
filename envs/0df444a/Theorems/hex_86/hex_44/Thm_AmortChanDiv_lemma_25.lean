-- Prove2me | Theorems.hex_86.hex_44.Thm_AmortChanDiv_lemma_25
-- name    : AmortChanDiv.lemma_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:24.747751+00:00
-- url     : https://prove2.me/theorems/86441881-edf1-5519-ae76-e49ab879ea82
-- title:
--   Lemma 25 — amortization collapse of $D$ for classical-quantum channels
-- statement:
--   For classical-quantum channels (164)-(165) with output states $\nu^x,\mu^x$: $D^{\mathcal A}(N\|M)=\max_xD(\nu^x\|\mu^x)$ (167).
--
--   Differences from the source:
--   - encoding: classical-quantum channels (164)-(165) with states ν^x, μ^x and orthonormal basis {|x⟩} → cqChannel ν, cqChannel μ : MatrixMap x b ℂ for families ν, μ of density matrices on a nonempty finite type x; reason: computational basis of ℂ^X; the same channels
--   - encoding: max_x over the finite alphabet X → ⨆ x over a nonempty finite type; reason: a supremum of finitely many values is their maximum
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 25, p. 30

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Lemma 25** (p. 30). For classical-quantum channels (164)-(165),
`D^A(N‖M) = max_x D(ν^x‖μ^x)` (167). -/
theorem lemma_25 {x : Type} [Fintype x] [DecidableEq x] [Nonempty x]
    (ν μ : x → Matrix b b ℂ) (hν : ∀ i, IsDensity (ν i)) (hμ : ∀ i, IsDensity (μ i)) :
    amortD relEntF (cqChannel ν) (cqChannel μ) = ⨆ i, relEnt (ν i) (μ i) := by sorry

end AmortChanDiv
