-- Prove2me | Theorems.hex_4d.hex_66.Thm_InteractionPictureSim_lemma_5
-- name    : InteractionPictureSim.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:07.934534+00:00
-- url     : https://prove2.me/theorems/4d66dcb1-83ae-57f2-9404-740d16f14e89
-- title:
--   Lemma 5 (corrected: max‖H‖t ≤ 1/e) — error from truncating and discretizing the Dyson series: $\|\mathcal T e^{-i\int_0^tH}-\sum_{k=0}^K(-it/M)^kB_k\|\le\epsilon$
-- statement:
--   Let $H:[0,t]\to\mathbb C^{N\times N}$ be differentiable, $t>0$, with $\|\dot H\|$ integrable on $[0,t]$ and $\langle\|\dot H\|\rangle=\frac1t\int_0^t\|\frac{dH(s)}{ds}\|ds$, and let $U$ be the time-ordered exponential $\mathcal T e^{-i\int_0^sH(r)dr}$ on $[0,t]$ ($U(0)=I$, $U'=-iHU$). Let $B_k=\sum_{0\le m_1<\cdots<m_k<M}H(m_kt/M)\cdots H(m_1t/M)$. For every $\epsilon\in(0,2^{1-e}]$, if
--   1. $\max_{s\in[0,t]}\|H(s)\|\,t\le1/e$ (**corrected**; the paper prints $\ln2$),
--   2. $K=\bigl\lceil-1+\frac{2\ln(2/\epsilon)}{\ln\ln(2/\epsilon)+1}\bigr\rceil$,
--   3. $M\in\mathbb N$ and $M\ge\max\bigl\{\frac{16t^2}{\epsilon}\bigl(\langle\|\dot H\|\rangle+\max_s\|H(s)\|^2\bigr),K^2\bigr\}$,
--
--   then
--   $$\Bigl\|\mathcal T\bigl[e^{-i\int_0^tH(s)ds}\bigr]-\sum_{k=0}^K(-it/M)^kB_k\Bigr\|\le\epsilon$$
--   in spectral norm.
--
--   Differences from the source:
--   - correction: condition 1: max_s ‖H(s)‖t ≤ ln 2 → maxNorm H t * t ≤ exp(−1), i.e. max_s ‖H(s)‖t ≤ 1/e; reason: false as printed: N = 1, H ≡ ln 2, t = 1, ε = 9.6·10^{−6} gives K = 6, and for every M ≥ 800756 = ⌈16(ln 2)²/ε⌉ the error |e^{−i ln 2} − Σ_{k≤6}(−i/M)^k C(M,k)(ln 2)^k| is ≥ 1.52·10^{−5} > ε (it tends to the truncation tail 1.52·10^{−5}); the proof of Lemma 11 (p. 18) uses max_s‖H(s)‖te ≤ 1, which is the corrected condition; with it Lemma 11 (ε1 = ε/2) and Lemma 12 (ε2 = ε/2, e^{αt} ≤ e^{1/e} < 2, so 8e^{αt} ≤ 16) give the bound
--   - reading: T[e^{−i∫_0^t H(s)ds}], the propagator of i∂_tψ = H(t)ψ (Eqs. (5)–(7)) → U t for any U with U 0 = 1 and HasDerivWithinAt U (−i·H s·U s) (Icc 0 t) s for every s ∈ [0, t] (IsPropagatorOn); reason: Eq. (5) defines T e^{…} as the time-evolution operator of the Schrödinger equation; for H continuous on [0, t] the linear ODE has exactly one solution on [0, t], so quantifying over it is the same operator
--   - reading: ⟨‖Ḣ‖⟩ := (1/t)∫_0^t ‖dH(s)/ds‖ ds, finiteness not stated → avgRate H t with the hypothesis IntervalIntegrable (‖derivWithin H (Icc 0 t) ·‖) on [0, t]; reason: if ∫‖Ḣ‖ = ∞ no natural number M satisfies the M-condition, so the printed statement is vacuous there and the hypothesis excludes nothing; without it Lean's Bochner integral would be 0 and make the M-condition too weak
--   - reading: dH(s)/ds for H differentiable on [0, t] → derivWithin H (Set.Icc 0 t) s (one-sided at the endpoints); reason: H is only assumed differentiable on the closed interval [0, t]
--   - reading: max_s ‖H(s)‖ → maxNorm H t = sSup {‖H s‖ : s ∈ [0, t]}; reason: H is only given (differentiable) on [0, t]; it is continuous there, so the set is nonempty and bounded and the sup is the attained maximum
--   - reading: B_k as printed in Lemma 5 and (16) (Appendix A's proof uses (A1)'s reversed order) → riemannDyson H t M k = Σ over strictly increasing m : Fin k → Fin M of H(m_k t/M)⋯H(m_1 t/M) (later times to the left), as in (16); reason: (A1)'s order is anti-time-ordered and contradicts (16), Lemma 5, (B11) and the proof's (A12); it is a typo, and with it the lemma fails for non-commuting H
--   - encoding: spectral norm ‖·‖ (p. 3) → Mathlib's L2 operator norm on Matrix (Fin N) (Fin N) ℂ (open scoped Matrix.Norms.L2Operator); reason: the same norm; Lean convention
--   - encoding: H : [0, t] → C^{N×N} → H : ℝ → Mat N, differentiable on Icc 0 t, with 0 < t; reason: only the values on [0, t] enter (propagator, maxNorm, avgRate and the samples m t/M with m < M); t > 0 is needed for the 1/t in ⟨‖Ḣ‖⟩
--   - encoding: K = ⌈…⌉ (an integer) → K : ℕ with (K : ℤ) = ⌈…⌉ (Int.ceil); reason: the ceiling's argument exceeds 1.3 on the whole range ε ∈ (0, 2^{1−e}], so K is a positive natural number
-- source:
--   Low, Wiebe, Hamiltonian Simulation in the Interaction Picture, arXiv:1805.00675v2, Lemma 5 (p. 6)

import Mathlib
import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson
import Definitions.hex_4f.hex_98.Def_InteractionPictureSim_RiemannSum

open scoped Matrix.Norms.L2Operator

namespace InteractionPictureSim

/-- **Lemma 5** (Error from truncating and discretizing the Dyson series; p. 6), corrected:
condition 1 is `max_s ‖H(s)‖ t ≤ 1/e` in place of the printed `ln 2` (false as printed).
Let `H : [0, t] → ℂ^{N×N}` be differentiable, `t > 0`, with `‖Ḣ‖` integrable on `[0, t]`,
`⟨‖Ḣ‖⟩ = (1/t) ∫_0^t ‖dH(s)/ds‖ ds`, and let `U` be the time-ordered exponential
`T e^{−i∫_0^s H}` on `[0, t]` (`U 0 = 1`, `U' = −iHU`). For every `ε ∈ (0, 2^{1−e}]`, if
1. `max_{s∈[0,t]} ‖H(s)‖ · t ≤ 1/e`,
2. `K = ⌈−1 + 2 ln(2/ε) / (ln ln(2/ε) + 1)⌉`,
3. `M ≥ max{(16t²/ε)(⟨‖Ḣ‖⟩ + max_s ‖H(s)‖²), K²}`,
then `‖U(t) − Σ_{k=0}^K (−it/M)^k B_k‖ ≤ ε` in spectral norm, where
`B_k = Σ_{0 ≤ m_1 < ⋯ < m_k < M} H(m_k t/M) ⋯ H(m_1 t/M)`. -/
theorem lemma_5 {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hHdot : IntervalIntegrable (fun s => ‖derivWithin H (Set.Icc 0 t) s‖) MeasureTheory.volume 0 t)
    (U : ℝ → Mat N) (hU : IsPropagatorOn H t U)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ (2 : ℝ) ^ (1 - Real.exp 1))
    (hαt : maxNorm H t * t ≤ Real.exp (-1))
    (K : ℕ) (hK : (K : ℤ) = ⌈-1 + 2 * Real.log (2 / ε) / (Real.log (Real.log (2 / ε)) + 1)⌉)
    (M : ℕ) (hM₁ : 16 * t ^ 2 / ε * (avgRate H t + maxNorm H t ^ 2) ≤ M)
    (hM₂ : (K : ℝ) ^ 2 ≤ M) :
    ‖U t - ∑ k ∈ Finset.range (K + 1), (-Complex.I * (t : ℂ) / (M : ℂ)) ^ k • riemannDyson H t M k‖
      ≤ ε := by sorry

end InteractionPictureSim
