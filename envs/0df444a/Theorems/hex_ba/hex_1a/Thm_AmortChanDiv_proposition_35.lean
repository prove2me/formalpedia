-- Prove2me | Theorems.hex_ba.hex_1a.Thm_AmortChanDiv_proposition_35
-- name    : AmortChanDiv.proposition_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:40.487035+00:00
-- url     : https://prove2.me/theorems/ba1a0f34-0cda-50f2-b104-1232fe4c1d1a
-- title:
--   Proposition 35 — channel exponents bounded by the $n$-copy state exponents
-- statement:
--   For environment-parametrized channels (239)-(240), $\varepsilon\in(0,1)$, $r>0$, $p\in(0,1)$ and every $n\ge1$: $\zeta_n(\varepsilon,N,M)\le\zeta_n(\varepsilon,\theta^N,\theta^M)$ (250), $H_n(r,N,M)\ge H_n(r,\theta^N,\theta^M)$ (251), $B_n(r,N,M)\le B_n(r,\theta^N,\theta^M)$ (252), $\xi_n(p,N,M)\le\xi_n(p,\theta^N,\theta^M)$ (253), the right sides being the state-discrimination quantities for $n$ copies of $\theta^N_E,\theta^M_E$.
--
--   Differences from the source:
--   - reading: ζ_n(ε,θ^N_E,θ^M_E), H_n, B_n, ξ_n of the environment states (never defined explicitly) → zetaStateN, hanStateN, hoeffStateN, chernStateN: optimization over tests 0 ≤ Λ ≤ I on E^{⊗n} with α_n = Tr[(I−Λ)(θ^N)^{⊗n}], β_n = Tr[Λ(θ^M)^{⊗n}]; reason: Figure 4 and (249) identify the protocol with a measurement on (θ^x)^{⊗n}
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 35, p. 41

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

/-- **Proposition 35** (p. 41). For environment-parametrized channels, `ε ∈ (0,1)`, `r > 0`,
`p ∈ (0,1)` and every `n ≥ 1`, each channel-discrimination quantity is bounded by the
corresponding `n`-copy state-discrimination quantity of `θ^N_E, θ^M_E` (250)-(253). -/
theorem proposition_35 [Nonempty a] {e : Type} [Fintype e] [DecidableEq e]
    (P : MatrixMap (a × e) b ℂ) (hP : IsCPTP P) (θN θM : Matrix e e ℂ) (hθN : IsDensity θN)
    (hθM : IsDensity θM)
    (ε r p : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (hn : 1 ≤ n) :
    zetaN ε n (envParam P θN) (envParam P θM) ≤ zetaStateN ε n θN θM ∧
    hanStateN r n θN θM ≤ hanN r n (envParam P θN) (envParam P θM) ∧
    hoeffN r n (envParam P θN) (envParam P θM) ≤ hoeffStateN r n θN θM ∧
    chernN p n (envParam P θN) (envParam P θM) ≤ chernStateN p n θN θM := by sorry

end AmortChanDiv
