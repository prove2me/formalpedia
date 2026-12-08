-- Prove2me | Theorems.hex_aa.hex_59.Thm_AmortChanDiv_proposition_34
-- name    : AmortChanDiv.proposition_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:34.615011+00:00
-- url     : https://prove2.me/theorems/aa593290-46ce-5bbc-b797-67fc07c3337f
-- title:
--   Proposition 34 — Stein bounds for environment-parametrized channels (corrected: $\overline\zeta_n\to\overline\zeta$ in (248))
-- statement:
--   For environment-parametrized channels (239)-(240), every $n\ge1$, $\varepsilon\in(0,1)$ and $\alpha>1$: $\zeta_n(\varepsilon,N,M)\le\frac1{1-\varepsilon}(D(\theta^N\|\theta^M)+\frac{h_2(\varepsilon)}n)$ (246) and $\zeta_n(\varepsilon,N,M)\le\widetilde D_\alpha(\theta^N\|\theta^M)+\frac\alpha{n(\alpha-1)}\log\frac1{1-\varepsilon}$ (247); and for every $\varepsilon\in(0,1)$, $\overline\zeta(\varepsilon,N,M)=\limsup_n\zeta_n(\varepsilon,N,M)\le D(\theta^N\|\theta^M)$ (248).
--
--   Differences from the source:
--   - correction: (248) prints ζ̄_n(ε,N,M) ≤ D(θ^N‖θ^M) (bar and subscript n) → limsup_n ζ_n(ε,N,M) ≤ relEnt θN θM; reason: notation: the sentence announces "the following asymptotic bound", and the bar denotes limsup_n (30); the subscript n is a typo
--   - encoding: n ∈ ℕ (number of channel uses) → 1 ≤ n; reason: the quantities carry a factor 1/n; n counts uses
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 34, p. 40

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

/-- **Proposition 34** (p. 40). For environment-parametrized channels, `n ≥ 1`, `ε ∈ (0,1)` and
`α > 1`: `ζ_n(ε,N,M) ≤ (1/(1−ε))(D(θ^N‖θ^M) + h₂(ε)/n)` (246),
`ζ_n(ε,N,M) ≤ D̃_α(θ^N‖θ^M) + (α/(n(α−1))) log₂(1/(1−ε))` (247), and
`limsup_n ζ_n(ε,N,M) ≤ D(θ^N‖θ^M)` (248). -/
theorem proposition_34 [Nonempty a] {e : Type} [Fintype e] [DecidableEq e]
    (P : MatrixMap (a × e) b ℂ) (hP : IsCPTP P) (θN θM : Matrix e e ℂ) (hθN : IsDensity θN)
    (hθM : IsDensity θM) :
    (∀ (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      zetaN ε n (envParam P θN) (envParam P θM) ≤
        (((1 / (1 - ε) : ℝ)) : EReal) * (relEnt θN θM + (((h2 ε / n : ℝ)) : EReal))) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ α : ℝ, 1 < α →
      zetaN ε n (envParam P θN) (envParam P θM) ≤
        sandwiched α θN θM + (((α / (n * (α - 1)) * Real.logb 2 (1 / (1 - ε)) : ℝ)) : EReal)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      limsup (fun n => zetaN ε n (envParam P θN) (envParam P θM)) atTop ≤ relEnt θN θM) := by sorry

end AmortChanDiv
