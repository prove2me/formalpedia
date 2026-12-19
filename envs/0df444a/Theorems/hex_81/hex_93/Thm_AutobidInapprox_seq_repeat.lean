-- Prove2me | Theorems.hex_81.hex_93.Thm_AutobidInapprox_seq_repeat
-- name    : AutobidInapprox.seq_repeat
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:56:18.854753+00:00
-- url     : https://prove2.me/theorems/8193cb39-ae39-5103-bb42-e584ca33df5f
-- title:
--   Repeating a second-price sequence preserves time-average RoS, revenue and welfare
-- statement:
--   Let $I$ be an instance of parallel second-price auctions and let $(m^{(t)},x^{(t)})_{t=1}^{T}$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1). For an integer $k\ge1$, define its $k$-fold repetition, a sequence of length $kT$, by
--
--   $$
--   \tilde m^{(t)}=m^{(\pi(t))},\qquad \tilde x^{(t)}=x^{(\pi(t))},\qquad \pi(t)=\big((t-1)\bmod T\big)+1\quad(1\le t\le kT).
--   $$
--
--   Then $(\tilde m^{(t)},\tilde x^{(t)})_{t=1}^{kT}$ is again a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints, and
--
--   $$
--   \mathrm{Rev}(\tilde m,\tilde x)=\mathrm{Rev}(m,x),\qquad \mathrm{Wel}(\tilde x)=\mathrm{Wel}(x),
--   $$
--
--   where $\mathrm{Rev}$ and $\mathrm{Wel}$ denote the time-averaged revenue and welfare of a sequence.
--
--   So the time-average constraints and objectives are invariant under repetition: anything achievable with $T$ rounds is achievable with every multiple of $T$ rounds. In particular, the optimal average revenue (or welfare) of length-$kT$ sequences is at least that of length-$T$ sequences.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19), time-average RoS constraints and sequence objectives

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox
/-- **Repeating a second-price sequence** (Definition 4.1, arXiv:2602.09110v1, pp. 18-19). If
`(m^{(t)}, x^{(t)})_{t=1}^{T}` is a second-price sequence satisfying the `β`-approximate time-average
RoS constraints, then for every `k ≥ 1` its `k`-fold repetition — the sequence of length `kT` whose
round `t` is round `((t - 1) mod T) + 1` of the original — is again such a sequence, with the same
average revenue and the same average welfare. -/
theorem seq_repeat {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T k : ℕ) (hk : 1 ≤ k)
    (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsSecondPriceSeq T β m x) :
    I.IsSecondPriceSeq (k * T) β (fun t => m ((t - 1) % T + 1)) (fun t => x ((t - 1) % T + 1)) ∧
      I.seqRevenue (k * T) (fun t => m ((t - 1) % T + 1)) (fun t => x ((t - 1) % T + 1)) =
        I.seqRevenue T m x ∧
      I.seqWelfare (k * T) (fun t => x ((t - 1) % T + 1)) = I.seqWelfare T x := by sorry

end AutobidInapprox
