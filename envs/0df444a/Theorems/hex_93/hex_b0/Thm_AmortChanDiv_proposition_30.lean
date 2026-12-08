-- Prove2me | Theorems.hex_93.hex_b0.Thm_AmortChanDiv_proposition_30
-- name    : AmortChanDiv.proposition_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:40.529544+00:00
-- url     : https://prove2.me/theorems/93b073ed-5b37-5e91-a507-3c47e48c00b3
-- title:
--   Proposition 30 — Hoeffding bounds for classical-quantum channels
-- statement:
--   For classical-quantum channels (164)-(165) and $r>0$: $\sup_{\alpha\in(0,1)}\frac{\alpha-1}\alpha(r-\max_xD_\alpha(\nu^x\|\mu^x))\le\underline B(r,N,M)$ (212) $\le\overline B(r,N,M)$ (213) $\le\sup_{\alpha\in(0,1)}\frac{\alpha-1}\alpha(r-\max_xD^\flat_\alpha(\nu^x\|\mu^x))$ (214), with $\underline B=\liminf_nB_n$, $\overline B=\limsup_nB_n$.
--
--   Differences from the source:
--   - encoding: under-/over-barred asymptotic quantities (30), (32), (34), (37)-(38) → liminf / limsup over n (atTop) in EReal; reason: these are the definitions (30)-(38)
--   - encoding: classical-quantum channels (164)-(165) with states ν^x, μ^x and orthonormal basis {|x⟩} → cqChannel ν, cqChannel μ : MatrixMap x b ℂ for families ν, μ of density matrices on a nonempty finite type x; reason: computational basis of ℂ^X; the same channels
--   - encoding: max_x over the finite alphabet X → ⨆ x over a nonempty finite type; reason: a supremum of finitely many values is their maximum
--   - encoding: adaptive strategies {Q, A} of Section III.A with n uses → published RegChannelRenyi.AdaptiveStrategy a b n (memory ℂ^{dim i + 1} of any dimension, CPTP interleaving maps, common initial state, final test 0 ≤ Q ≤ I), uses indexed 0, …, n−1; reason: same strategies up to relabelling
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Proposition 30, p. 36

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

/-- **Proposition 30** (p. 36). For classical-quantum channels and `r > 0`,
`sup_{α∈(0,1)} ((α−1)/α)(r − max_x D_α(ν^x‖μ^x)) ≤ liminf_n B_n(r,N,M)` (212)
`≤ limsup_n B_n(r,N,M)` (213) `≤ sup_{α∈(0,1)} ((α−1)/α)(r − max_x D♭_α(ν^x‖μ^x))` (214). -/
theorem proposition_30 {x : Type} [Fintype x] [DecidableEq x] [Nonempty x]
    (ν μ : x → Matrix b b ℂ) (hν : ∀ i, IsDensity (ν i)) (hμ : ∀ i, IsDensity (μ i))
    (r : ℝ) (hr : 0 < r) :
    (⨆ (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1),
        (((α - 1) / α : ℝ) : EReal) * ((r : EReal) - ⨆ i, petz α (ν i) (μ i))) ≤
      liminf (fun n => hoeffN r n (cqChannel ν) (cqChannel μ)) atTop ∧
    liminf (fun n => hoeffN r n (cqChannel ν) (cqChannel μ)) atTop ≤
      limsup (fun n => hoeffN r n (cqChannel ν) (cqChannel μ)) atTop ∧
    limsup (fun n => hoeffN r n (cqChannel ν) (cqChannel μ)) atTop ≤
      ⨆ (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1),
        (((α - 1) / α : ℝ) : EReal) * ((r : EReal) - ⨆ i, logEuclid α (ν i) (μ i)) := by sorry

end AmortChanDiv
