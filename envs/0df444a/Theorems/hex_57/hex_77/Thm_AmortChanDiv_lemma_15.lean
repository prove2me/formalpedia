-- Prove2me | Theorems.hex_57.hex_77.Thm_AmortChanDiv_lemma_15
-- name    : AmortChanDiv.lemma_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:54.402216+00:00
-- url     : https://prove2.me/theorems/577778a1-5cdf-5f17-b388-5143e7863edb
-- title:
--   Lemma 15 — energy-constrained meta-converse
-- statement:
--   For a faithful generalized divergence with the direct-sum property (49), a Hamiltonian $H\ge0$, $E\ge0$, $n\ge1$, and an adaptive strategy obeying the average energy constraint (40): $\mathbf D(\zeta(p)\|\zeta(q))\le n\,\mathbf D^{\mathcal A}_{H,E}(N\|M)$ (119).
--
--   Differences from the source:
--   - reading: "the channel discrimination protocol has an average energy constraint as in (40)" → EnergyOK: (1/n) Σ_i Tr[H ρ_{A_i}] ≤ E and (1/n) Σ_i Tr[H τ_{A_i}] ≤ E (inputs under both hypotheses); reason: (40) is written for ρ_{A_i}; the proof (p. 22) uses that both reduced states satisfy it
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: n ∈ ℕ (number of channel uses) → 1 ≤ n; reason: the quantities carry a factor 1/n; n counts uses
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 15, p. 22

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences
import Definitions.hex_cd.hex_cc.Def_AmortChanDiv_Discrimination

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Lemma 15** (p. 22). For a faithful generalized divergence with the direct-sum property (49)
and an adaptive strategy obeying the average energy constraint (40) (Hamiltonian `H ≥ 0`,
`E ≥ 0`), `D(ζ(p)‖ζ(q)) ≤ n · D^A_{H,E}(N‖M)` (119). -/
theorem lemma_15 [Nonempty a] (D : DivFamily) (hD : IsGenDiv D) (hF : IsFaithful D)
    (hDS : HasDirectSum D) (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (H : Matrix a a ℂ) (hH : H.PosSemidef)
    (E : ℝ) (hE : 0 ≤ E) (n : ℕ) (hn : 1 ≤ n) (S : AdaptiveStrategy a b n)
    (hS : EnergyOK S H E N M) :
    D (Fin 2) (binState (probQ S N)) (binState (probQ S M)) ≤
      (n : EReal) * amortDHE D H E N M := by sorry

end AmortChanDiv
