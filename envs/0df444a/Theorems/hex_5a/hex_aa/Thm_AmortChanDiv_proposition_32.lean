-- Prove2me | Theorems.hex_5a.hex_aa.Thm_AmortChanDiv_proposition_32
-- name    : AmortChanDiv.proposition_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:35.847202+00:00
-- url     : https://prove2.me/theorems/5aaab0fa-2308-5c7b-8bd3-ed4369e0ba15
-- title:
--   Proposition 32 — Chernoff bounds for classical-quantum channels (corrected: notation of the hypothesis and of $C^\flat$)
-- statement:
--   For classical-quantum channels $X\to B$ (164)-(165) and every prior $p\in(0,1)$: $\max_xC(\nu^x\|\mu^x)\le\underline\xi(N,M)$ (234) $\le\overline\xi(N,M)$ (235) $\le\min\{\max_x\widetilde D_{1/2}(\nu^x\|\mu^x),C(\nu^{\rm all}\|\mu^{\rm all}),\max_xC^\flat(\nu^x\|\mu^x)\}$ (236), with $\underline\xi=\liminf_n\xi_n(p,\cdot)$, $\overline\xi=\limsup_n\xi_n(p,\cdot)$ and $\nu^{\rm all}=\bigotimes_x\nu^x$ (230)-(231).
--
--   Differences from the source:
--   - correction: "Let N_{A→B}, M_{X→B} ∈ Q(A → B) be classical-quantum channels, as defined in (164) and (165)" → N = cqChannel ν, M = cqChannel μ, both X → B; reason: notation: (164)-(165) define both channels on X → B
--   - correction: max_x C♭_α(ν^x‖μ^x) in (236) → max_x C♭(ν^x‖μ^x) (chernoffFlat); reason: notation: C♭ of (19) already takes the supremum over α ∈ [0,1]; no α is in scope, and the statement itself says "C♭ is defined in (19)"
--   - reading: ξ̲, ξ̄ defined in (37)-(38) through any p ∈ (0,1) (equal to the p = 1/2 versions by [18, Theorem 12]) → the bounds for liminf_n / limsup_n ξ_n(p,N,M) for every p ∈ (0,1); reason: the left forms of (37)-(38) for every admissible p; no quoted result needed
--   - encoding: classical-quantum channels (164)-(165) with states ν^x, μ^x and orthonormal basis {|x⟩} → cqChannel ν, cqChannel μ : MatrixMap x b ℂ for families ν, μ of density matrices on a nonempty finite type x; reason: computational basis of ℂ^X; the same channels
--   - encoding: max_x over the finite alphabet X → ⨆ x over a nonempty finite type; reason: a supremum of finitely many values is their maximum
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 32, p. 38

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

/-- **Proposition 32** (p. 38). For classical-quantum channels `X → B` and every prior
`p ∈ (0,1)` of (37)-(38): `max_x C(ν^x‖μ^x) ≤ liminf_n ξ_n(p,N,M)` (234) `≤ limsup_n ξ_n(p,N,M)`
(235) `≤ min{max_x D̃_{1/2}(ν^x‖μ^x), C(ν^all‖μ^all), max_x C♭(ν^x‖μ^x)}` (236). -/
theorem proposition_32 {x : Type} [Fintype x] [DecidableEq x] [Nonempty x]
    (ν μ : x → Matrix b b ℂ) (hν : ∀ i, IsDensity (ν i)) (hμ : ∀ i, IsDensity (μ i))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (⨆ i, chernoff (ν i) (μ i)) ≤ liminf (fun n => chernN p n (cqChannel ν) (cqChannel μ)) atTop ∧
    liminf (fun n => chernN p n (cqChannel ν) (cqChannel μ)) atTop ≤
      limsup (fun n => chernN p n (cqChannel ν) (cqChannel μ)) atTop ∧
    limsup (fun n => chernN p n (cqChannel ν) (cqChannel μ)) atTop ≤
      min (⨆ i, sandwiched (1 / 2) (ν i) (μ i))
        (min (chernoff (kronAll ν) (kronAll μ)) (⨆ i, chernoffFlat (ν i) (μ i))) := by sorry

end AmortChanDiv
