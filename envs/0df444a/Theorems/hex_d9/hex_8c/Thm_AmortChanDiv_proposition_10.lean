-- Prove2me | Theorems.hex_d9.hex_8c.Thm_AmortChanDiv_proposition_10
-- name    : AmortChanDiv.proposition_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:55.298806+00:00
-- url     : https://prove2.me/theorems/d98c7f80-573d-523c-9397-3f451196b48d
-- title:
--   Proposition 10 — $\widetilde D^{\mathcal A}_\alpha\le D_{\max}$ and amortization collapse of $D_{\max}$
-- statement:
--   For quantum channels $N,M$ and every $\alpha\ge1$: $\widetilde D^{\mathcal A}_\alpha(N\|M)\le D_{\max}(N\|M)$ (84) (with $\widetilde D_1=D$), and $D^{\mathcal A}_{\max}(N\|M)=D_{\max}(N\|M)$ (85).
--
--   Differences from the source:
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 10, p. 18

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 10** (p. 18). For every `α ≥ 1`, `D̃^A_α(N‖M) ≤ D_max(N‖M)` (84) (with
`D̃_1 = D`), and `D^A_max(N‖M) = D_max(N‖M)` (85). -/
theorem proposition_10 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    (∀ α : ℝ, 1 ≤ α → amortD (sandF α) N M ≤ chanD dmaxF N M) ∧
    amortD dmaxF N M = chanD dmaxF N M := by sorry

end AmortChanDiv
