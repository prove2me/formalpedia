-- Prove2me | Theorems.hex_c9.hex_7e.Thm_InteractionPictureSim_lemma_12
-- name    : InteractionPictureSim.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:07.063662+00:00
-- url     : https://prove2.me/theorems/c97e2d89-87cc-5687-8428-b4fa85816387
-- title:
--   Lemma 12 — Riemann-sum error $\le\epsilon_2$ for $M\ge\max\{\tfrac{4t^2}{\epsilon_2}e^{\alpha t}(\langle\|\dot H\|\rangle+\alpha^2),K^2\}$, $\alpha=\max_s\|H(s)\|$
-- statement:
--   Let $H:\mathbb R\to\mathbb C^{N\times N}$ be differentiable on $[0,t]$, $t>0$, with $\|\dot H\|$ integrable on $[0,t]$, and $\langle\|\dot H\|\rangle=\frac1t\int_0^t\|\frac{dH(s)}{ds}\|ds$. Let $D_k$ be the Dyson terms and $B_k=\sum_{0\le m_1<\cdots<m_k<M}H(m_kt/M)\cdots H(m_1t/M)$. For every integer $K\ge0$, every $\epsilon_2>0$ and every $M\in\mathbb N$ with
--   1. $M\ge\frac{t^2}{\epsilon_2}\,4e^{\max_s\|H(s)\|t}\bigl(\langle\|\dot H\|\rangle+\max_s\|H(s)\|^2\bigr)$,
--   2. $M\ge K^2$,
--
--   $$\Bigl\|\sum_{k=0}^K(-i)^kD_k-\sum_{k=0}^K\Bigl(-i\frac tM\Bigr)^kB_k\Bigr\|\le\epsilon_2$$
--   in spectral norm (maxima over $s\in[0,t]$).
--
--   Differences from the source:
--   - reading: B_k: Eq. (16) and Lemma 5 sum over 0 ≤ m_1 < ⋯ < m_k < M; (A1) prints 0 ≤ m_k < ⋯ < m_1 < M with the same product H(m_kΔ)⋯H(m_1Δ) → riemannDyson H t M k = Σ over strictly increasing m : Fin k → Fin M of H(m_k t/M)⋯H(m_1 t/M) (later times to the left), as in (16); reason: (A1)'s order is anti-time-ordered and contradicts (16), Lemma 5, (B11) and the proof's (A12); it is a typo, and with it the lemma fails for non-commuting H
--   - reading: ⟨‖Ḣ‖⟩ := (1/t)∫_0^t ‖dH(s)/ds‖ ds, finiteness not stated → avgRate H t with the hypothesis IntervalIntegrable (‖derivWithin H (Icc 0 t) ·‖) on [0, t]; reason: if ∫‖Ḣ‖ = ∞ no natural number M satisfies the M-condition, so the printed statement is vacuous there and the hypothesis excludes nothing; without it Lean's Bochner integral would be 0 and make the M-condition too weak
--   - reading: dH(s)/ds for H differentiable on [0, t] → derivWithin H (Set.Icc 0 t) s (one-sided at the endpoints); reason: H is only assumed differentiable on the closed interval [0, t]
--   - reading: max_s ‖H(s)‖ → maxNorm H t = sSup {‖H s‖ : s ∈ [0, t]}; reason: H is only given (differentiable) on [0, t]; it is continuous there, so the set is nonempty and bounded and the sup is the attained maximum
--   - encoding: D_k = (1/k!)∫_0^t⋯∫_0^t T[H(t_k)⋯H(t_1)] d^k t → dysonTerm H k t: D_0 = 1, D_{k+1}(τ) = ∫_0^τ H(s) D_k(s) ds; reason: the time-ordered integral over the cube [0, t]^k divided by k! is the integral of H(t_k)⋯H(t_1) over the ordered simplex 0 ≤ t_1 ≤ ⋯ ≤ t_k ≤ t (p. 3), which the iterated integrals compute
--   - encoding: spectral norm ‖·‖ (p. 3) → Mathlib's L2 operator norm on Matrix (Fin N) (Fin N) ℂ (open scoped Matrix.Norms.L2Operator); reason: the same norm; Lean convention
--   - encoding: ⟨‖Ḣ‖⟩ with the factor 1/t → 0 < t; reason: the factor 1/t is undefined at t = 0; excluding it removes only the undefined case
--   - generalization: M a number of time steps (Δ = t/M, so M ≥ 1) → M ∈ ℕ, M = 0 allowed; reason: M = 0 satisfies the two conditions only when H ≡ 0 on [0, t] and K = 0, where both sums equal I; every M ≥ 1 is the source's statement
-- source:
--   Low, Wiebe, Hamiltonian Simulation in the Interaction Picture, arXiv:1805.00675v2, Lemma 12 (p. 18)

import Mathlib
import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson
import Definitions.hex_4f.hex_98.Def_InteractionPictureSim_RiemannSum

open scoped Matrix.Norms.L2Operator

namespace InteractionPictureSim

/-- **Lemma 12** (Appendix A, p. 18). Let `H : ℝ → ℂ^{N×N}` be differentiable on `[0, t]`,
`t > 0`, with `‖Ḣ‖` integrable on `[0, t]`, and `⟨‖Ḣ‖⟩ = (1/t) ∫_0^t ‖dH(s)/ds‖ ds`. For every
integer `K ≥ 0`, every `ε₂ > 0` and every `M` with
`M ≥ (t²/ε₂) · 4 e^{max_s ‖H(s)‖ t} (⟨‖Ḣ‖⟩ + max_s ‖H(s)‖²)` and `M ≥ K²`,
`‖Σ_{k=0}^K (−i)^k D_k − Σ_{k=0}^K (−i t/M)^k B_k‖ ≤ ε₂` in spectral norm, where `D_k` is the Dyson
term and `B_k = Σ_{0 ≤ m_1 < ⋯ < m_k < M} H(m_k t/M) ⋯ H(m_1 t/M)`. -/
theorem lemma_12 {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hHdot : IntervalIntegrable (fun s => ‖derivWithin H (Set.Icc 0 t) s‖) MeasureTheory.volume 0 t)
    (K : ℕ) (ε₂ : ℝ) (hε₂ : 0 < ε₂) (M : ℕ)
    (hM₁ : t ^ 2 / ε₂ * 4 * Real.exp (maxNorm H t * t) * (avgRate H t + maxNorm H t ^ 2) ≤ M)
    (hM₂ : (K : ℝ) ^ 2 ≤ M) :
    ‖∑ k ∈ Finset.range (K + 1), (-Complex.I) ^ k • dysonTerm H k t -
        ∑ k ∈ Finset.range (K + 1), (-Complex.I * (t : ℂ) / (M : ℂ)) ^ k • riemannDyson H t M k‖
      ≤ ε₂ := by sorry

end InteractionPictureSim
