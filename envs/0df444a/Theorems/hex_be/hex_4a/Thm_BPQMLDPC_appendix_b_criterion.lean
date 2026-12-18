-- Prove2me | Theorems.hex_be.hex_4a.Thm_BPQMLDPC_appendix_b_criterion
-- name    : BPQMLDPC.appendix_b_criterion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:41.068575+00:00
-- url     : https://prove2.me/theorems/be4a24b3-433a-5ee4-b163-452a2999a2c0
-- title:
--   Appendix B — for ternary PSCs on the $(3,12)$ tree, $F_t(W)\le1.9\cdot10^{-3}$ certifies double-exponential decay and $W\in\mathrm{Reg}_{\rm BPQM}(3,12)$
-- statement:
--   Let $q=3$, $(d_v,d_c)=(3,12)$, $T(x)=((1+2x)^{11}-1)^2$, $\delta=1.9\cdot10^{-3}$, $\nu_\delta=\big(((1+2\delta)^{11}-1)/\delta\big)^2$ and $\beta_\delta=-\log(\nu_\delta\delta)$. Then
--   1. for every symmetric ternary PSC $W$ and every $t$: $F_{t+1}(W)\le F(W)T(F_t(W))\le T(F_t(W))$ (Eq. (27));
--   2. $T$ has a unique positive fixed point $\delta_\star$, with $1.98552\cdot10^{-3}<\delta_\star<1.98553\cdot10^{-3}$, and $\delta<\delta_\star$;
--   3. $0.955285<\nu_\delta\delta<0.955287$, so $\nu_\delta\delta<1$ and $\beta_\delta>0$;
--   4. whenever $F_t(W)\le\delta$: $F_{t+1}(W)\le\nu_\delta F_t(W)^2\le(\nu_\delta\delta)F_t(W)\le F_t(W)$, and for every $s\ge0$, $F_{t+s}(W)\le\nu_\delta^{-1}(\nu_\delta F_t(W))^{2^s}\le\nu_\delta^{-1}\exp(-\beta_\delta2^s)$;
--   5. if $F_t(W)\le\delta$ for some $t$, then $W\in\mathrm{Reg}_{\rm BPQM}(3,12)$.
--
--   Differences from the source:
--   - reading: δ⋆ ≈ 1.98552 × 10⁻³ and ν_δ δ ≈ 0.955286 → 1.98552·10⁻³ < δ⋆ < 1.98553·10⁻³ and 0.955285 < ν_δ δ < 0.955287; reason: the printed approximations made precise at their printed number of digits (δ⋆ = 1.985521…·10⁻³, ν_δ δ = 0.9552858…)
--   - encoding: δ := 1.9 × 10⁻³ → δ = 19/10000; reason: exact value
--   - encoding: whenever 0 ≤ F_t(W) ≤ δ → whenever F_t(W) ≤ δ; reason: F_t(W) ≥ 0 always (a fidelity average)
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Appendix B, p. 36

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels
import Definitions.hex_52.hex_e4.Def_BPQMLDPC_Trees

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Appendix B, p. 36 (finite-iteration criterion): for symmetric ternary PSCs
and the `(3, 12)`-regular ensemble, with `T(x) = ((1 + 2x)^{11} − 1)²`, `δ = 1.9·10⁻³`,
`ν_δ = (((1 + 2δ)^{11} − 1)/δ)²` and `β_δ = −log(ν_δ δ)`:
(a) `F_{t+1}(W) ≤ F(W)((1 + 2F_t(W))^{11} − 1)² ≤ ((1 + 2F_t(W))^{11} − 1)²` (Eq. (27));
(b) `T` has a unique positive fixed point `δ⋆` (`δ⋆ ≈ 1.98552·10⁻³`), and `δ < δ⋆`;
(c) `ν_δ δ < 1` (`ν_δ δ ≈ 0.955286`) and `β_δ > 0`;
(d) whenever `0 ≤ F_t(W) ≤ δ`: `F_{t+1}(W) ≤ ν_δ F_t(W)² ≤ (ν_δ δ)F_t(W) ≤ F_t(W) ≤ δ`, and for every
`s ≥ 0`, `F_{t+s}(W) ≤ ν_δ⁻¹(ν_δ F_t(W))^{2^s} ≤ ν_δ⁻¹ exp(−β_δ 2^s)`;
(e) if `F_t(W) ≤ δ` for some `t`, then `W ∈ Reg_BPQM(3, 12)`. -/
theorem appendix_b_criterion :
    let T : ℝ → ℝ := fun x => ((1 + 2 * x) ^ 11 - 1) ^ 2
    let δ : ℝ := 19 / 10000
    let ν : ℝ := (((1 + 2 * δ) ^ 11 - 1) / δ) ^ 2
    let β : ℝ := -Real.log (ν * δ)
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ : ZMod 3 → EuclideanSpace ℂ ι), IsSymPSC ψ →
      ∀ t : ℕ, regFid 3 12 ψ (t + 1) ≤ chanFid (pureChan ψ) * T (regFid 3 12 ψ t) ∧
        chanFid (pureChan ψ) * T (regFid 3 12 ψ t) ≤ T (regFid 3 12 ψ t)) ∧
    (∃ δs : ℝ, 0 < δs ∧ T δs = δs ∧ (∀ x : ℝ, 0 < x → T x = x → x = δs) ∧ δ < δs ∧
      (198552 : ℝ) / 10 ^ 8 < δs ∧ δs < (198553 : ℝ) / 10 ^ 8) ∧
    (ν * δ < 1 ∧ (955285 : ℝ) / 10 ^ 6 < ν * δ ∧ ν * δ < (955287 : ℝ) / 10 ^ 6 ∧ 0 < β) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ : ZMod 3 → EuclideanSpace ℂ ι), IsSymPSC ψ →
      ∀ t : ℕ, regFid 3 12 ψ t ≤ δ →
        (regFid 3 12 ψ (t + 1) ≤ ν * regFid 3 12 ψ t ^ 2 ∧
          ν * regFid 3 12 ψ t ^ 2 ≤ (ν * δ) * regFid 3 12 ψ t ∧
          (ν * δ) * regFid 3 12 ψ t ≤ regFid 3 12 ψ t) ∧
        ∀ s : ℕ, regFid 3 12 ψ (t + s) ≤ ν⁻¹ * (ν * regFid 3 12 ψ t) ^ (2 ^ s) ∧
          ν⁻¹ * (ν * regFid 3 12 ψ t) ^ (2 ^ s) ≤ ν⁻¹ * Real.exp (-β * 2 ^ s)) ∧
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ψ : ZMod 3 → EuclideanSpace ℂ ι), IsSymPSC ψ →
      (∃ t : ℕ, regFid 3 12 ψ t ≤ δ) → RegBPQM 3 12 ψ) := by sorry

end BPQMLDPC
