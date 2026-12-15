-- Prove2me | Theorems.hex_5a.hex_b4.Thm_AmortChanDiv_proposition_5
-- name    : AmortChanDiv.proposition_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:25.493619+00:00
-- url     : https://prove2.me/theorems/5ab4495f-84fa-5c04-8555-4cc57b9af462
-- title:
--   Proposition 5 — strong faithfulness of the amortized channel divergence
-- statement:
--   If a generalized divergence $\mathbf D$ is strongly faithful on states, then for quantum channels $N,M$: $\mathbf D^{\mathcal A}(N\|M)=0$ if and only if $N=M$.
--
--   Differences from the source:
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 5, p. 14

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Proposition 5** (Faithfulness, p. 14). If the generalized divergence is strongly faithful on
states, then `D^A(N‖M) = 0` iff `N = M`. -/
theorem proposition_5 [Nonempty a] (D : DivFamily) (hD : IsGenDiv D)
    (hSF : IsStronglyFaithful D) (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) :
    amortD D N M = 0 ↔ N = M := by sorry

end AmortChanDiv
