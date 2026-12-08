-- Prove2me | Theorems.hex_ad.hex_36.Thm_AmortChanDiv_proposition_8
-- name    : AmortChanDiv.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:27.060223+00:00
-- url     : https://prove2.me/theorems/ad360e67-9d6c-5d37-8cfd-7e61bca1a1d3
-- title:
--   Proposition 8 — stability under tensoring with an identity channel
-- statement:
--   For every generalized divergence, quantum channels $N,M$ and the identity channel $I_R$ on a finite system $R$ of any (nonzero) size: $\mathbf D^{\mathcal A}(I_R\otimes N\|I_R\otimes M)=\mathbf D^{\mathcal A}(N\|M)$ (75).
--
--   Differences from the source:
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 8, p. 16

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 8** (Stability, p. 16). `D^A(I_R ⊗ N ‖ I_R ⊗ M) = D^A(N‖M)` (75) for the identity
channel on a quantum system `R` of arbitrary (finite, nonzero) size. -/
theorem proposition_8 [Nonempty a] {r : Type} [Fintype r] [DecidableEq r] [Nonempty r]
    (D : DivFamily) (hD : IsGenDiv D) (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    amortD D (idTensor r N) (idTensor r M) = amortD D N M := by sorry

end AmortChanDiv
