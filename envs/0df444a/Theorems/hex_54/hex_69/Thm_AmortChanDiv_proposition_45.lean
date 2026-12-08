-- Prove2me | Theorems.hex_54.hex_69.Thm_AmortChanDiv_proposition_45
-- name    : AmortChanDiv.proposition_45
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:49.853668+00:00
-- url     : https://prove2.me/theorems/5469d16e-94c8-5989-9120-f2d0a410c3e4
-- title:
--   Proposition 45 — amortization collapse of the c-distance and the Bures distance
-- statement:
--   For quantum channels $N,M$: $c^{\mathcal A}(N,M)=c(N,M)$ and $B^{\mathcal A}(N\|M)=B(N\|M)$ (A18).
--
--   Differences from the source:
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 45, p. 48

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 45** (p. 48). `c^A(N,M) = c(N,M)` and `B^A(N‖M) = B(N‖M)` (A18). -/
theorem proposition_45 [Nonempty a] (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    amortD cDistF N M = chanD cDistF N M ∧ amortD buresF N M = chanD buresF N M := by sorry

end AmortChanDiv
