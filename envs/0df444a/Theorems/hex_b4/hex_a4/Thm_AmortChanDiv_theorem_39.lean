-- Prove2me | Theorems.hex_b4.hex_a4.Thm_AmortChanDiv_theorem_39
-- name    : AmortChanDiv.theorem_39
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:37.938103+00:00
-- url     : https://prove2.me/theorems/b4a4ba5d-6b4f-5552-8d25-458aa36b30eb
-- title:
--   Theorem 39 — energy-constrained Stein bound against a replacer channel (corrected: $\varepsilon\in(0,1)$ in (281))
-- statement:
--   For a quantum channel $N:A\to B$, a replacer channel $R(\cdot)=\operatorname{Tr}(\cdot)\tau_B$, a Hamiltonian $H_A\ge0$ and $E\ge0$: for $n\ge1$ and $\varepsilon\in(0,1)$, $\zeta_n(\varepsilon,N,R,H,E)\le\frac1{1-\varepsilon}(D_{H,E}(N\|R)+\frac{h_2(\varepsilon)}n)$ (281); and $\lim_{\varepsilon\to0}\lim_n\zeta_n(\varepsilon,N,R,H,E)=D_{H,E}(N\|R)$ (282), i.e. both $\liminf_n$ and $\limsup_n$ of $\zeta_n(\varepsilon,N,R,H,E)$ tend to $D_{H,E}(N\|R)$ as $\varepsilon\to0^+$.
--
--   Differences from the source:
--   - correction: ε ∈ (0, 1] in (281) → ε ∈ (0, 1); reason: boundary: at ε = 1 the factor 1/(1−ε) is undefined; (281) is derived from (124) of Proposition 16, which has ε ∈ [0,1)
--   - reading: lim_{ε→0} lim_{n→∞} ζ_n(ε,N,R,H,E) (282) → Tendsto of ε ↦ liminf_n ζ_n and of ε ↦ limsup_n ζ_n as ε → 0⁺; reason: as for Theorem 24: both together give the iterated limit without assuming the inner limit exists
--   - reading: D_{H,E}(N‖R) (117)/(272) → chanDHE: pure ψ_RA with R ≅ A and Tr[H ψ_A] ≤ E; reason: (117)
--   - reading: energy-constrained protocol (40)-(41) → EnergyOK on the channel inputs under both hypotheses; reason: as in Lemma 15
--   - encoding: n ∈ ℕ (number of channel uses) → 1 ≤ n; reason: the quantities carry a factor 1/n; n counts uses
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Theorem 39, p. 44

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

/-- **Theorem 39** (p. 44; corrected: `ε ∈ (0,1)` in (281)). For a channel `N`, a replacer
channel `R(·) = Tr(·) τ_B`, `H_A ≥ 0` and `E ≥ 0`: for `n ≥ 1` and `ε ∈ (0,1)`,
`ζ_n(ε,N,R,H,E) ≤ (1/(1−ε))(D_{H,E}(N‖R) + h₂(ε)/n)` (281), and
`lim_{ε→0} lim_n ζ_n(ε,N,R,H,E) = D_{H,E}(N‖R)` (282), the inner limit read through both
`liminf_n` and `limsup_n`. -/
theorem theorem_39 [Nonempty a] (N : MatrixMap a b ℂ) (hN : IsCPTP N) (τ : Matrix b b ℂ) (hτ : IsDensity τ)
    (H : Matrix a a ℂ) (hH : H.PosSemidef) (E : ℝ) (hE : 0 ≤ E) :
    (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      zetaNHE ε n N (replacer τ) H E ≤
        (((1 / (1 - ε) : ℝ)) : EReal) *
          (chanDHE relEntF H E N (replacer τ) + (((h2 ε / n : ℝ)) : EReal))) ∧
    Tendsto (fun ε : ℝ => liminf (fun n => zetaNHE ε n N (replacer τ) H E) atTop) (𝓝[>] 0)
      (𝓝 (chanDHE relEntF H E N (replacer τ))) ∧
    Tendsto (fun ε : ℝ => limsup (fun n => zetaNHE ε n N (replacer τ) H E) atTop) (𝓝[>] 0)
      (𝓝 (chanDHE relEntF H E N (replacer τ))) := by sorry

end AmortChanDiv
