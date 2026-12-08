-- Prove2me | Theorems.hex_af.hex_a4.Thm_AmortChanDiv_theorem_24
-- name    : AmortChanDiv.theorem_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:29.362937+00:00
-- url     : https://prove2.me/theorems/afa45802-0f71-5959-8dd5-320af6bbcfd7
-- title:
--   Theorem 24 — Stein's lemma for classical-quantum channels: $\lim_{\varepsilon\to0}\lim_n\zeta_n=\max_xD(\nu^x\|\mu^x)$
-- statement:
--   For classical-quantum channels (164)-(165): $\lim_{\varepsilon\to0}\lim_{n\to\infty}\zeta_n(\varepsilon,N,M)=\max_xD(\nu^x\|\mu^x)$ (166). Both $\liminf_n\zeta_n(\varepsilon,N,M)$ and $\limsup_n\zeta_n(\varepsilon,N,M)$ tend to $\max_xD(\nu^x\|\mu^x)$ as $\varepsilon\to0^+$ (in $[0,+\infty]$).
--
--   Differences from the source:
--   - reading: lim_{ε→0} lim_{n→∞} ζ_n(ε,N,M) (166) → Tendsto of ε ↦ liminf_n ζ_n(ε) and of ε ↦ limsup_n ζ_n(ε) as ε → 0⁺ (𝓝[>] 0); reason: the proof bounds limsup_n via Proposition 16 and liminf_n via product strategies; both together give the iterated limit whenever the inner limit exists, without assuming it
--   - encoding: classical-quantum channels (164)-(165) with states ν^x, μ^x and orthonormal basis {|x⟩} → cqChannel ν, cqChannel μ : MatrixMap x b ℂ for families ν, μ of density matrices on a nonempty finite type x; reason: computational basis of ℂ^X; the same channels
--   - encoding: max_x over the finite alphabet X → ⨆ x over a nonempty finite type; reason: a supremum of finitely many values is their maximum
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Theorem 24, p. 30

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

/-- **Theorem 24** (Stein's lemma for classical-quantum channels, p. 30).
`lim_{ε→0} lim_{n→∞} ζ_n(ε,N,M) = max_x D(ν^x‖μ^x)` (166), with the inner limit read through
both `liminf_n` and `limsup_n`. -/
theorem theorem_24 {x : Type} [Fintype x] [DecidableEq x] [Nonempty x]
    (ν μ : x → Matrix b b ℂ) (hν : ∀ i, IsDensity (ν i)) (hμ : ∀ i, IsDensity (μ i)) :
    Tendsto (fun ε : ℝ => liminf (fun n => zetaN ε n (cqChannel ν) (cqChannel μ)) atTop) (𝓝[>] 0)
      (𝓝 (⨆ i, relEnt (ν i) (μ i))) ∧
    Tendsto (fun ε : ℝ => limsup (fun n => zetaN ε n (cqChannel ν) (cqChannel μ)) atTop) (𝓝[>] 0)
      (𝓝 (⨆ i, relEnt (ν i) (μ i))) := by sorry

end AmortChanDiv
