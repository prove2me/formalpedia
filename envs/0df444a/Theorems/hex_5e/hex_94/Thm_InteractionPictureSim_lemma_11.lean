-- Prove2me | Theorems.hex_5e.hex_94.Thm_InteractionPictureSim_lemma_11
-- name    : InteractionPictureSim.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:22.400573+00:00
-- url     : https://prove2.me/theorems/5e9482f3-4a31-5907-84d8-61b4fdb4c05a
-- title:
--   Lemma 11 (corrected: max‖H‖t ≤ 1/e) — truncating the Dyson series at order $K$: $\|\mathcal T e^{-i\int_0^tH}-\sum_{k\le K}(-i)^kD_k\|\le\epsilon_1$
-- statement:
--   Let $H:\mathbb R\to\mathbb C^{N\times N}$ be differentiable on $[0,t]$, $t\ge0$, and let $U$ be the time-ordered exponential $\mathcal T e^{-i\int_0^sH(r)dr}$ on $[0,t]$ ($U(0)=I$, $U'=-iHU$). Let $D_k$ be the Dyson terms. For every $\epsilon_1\in(0,2^{-e}]$, if
--   1. $K\in\mathbb N$ and $K\ge\bigl\lceil-1+\frac{2\ln(1/\epsilon_1)}{\ln\ln(1/\epsilon_1)+1}\bigr\rceil$,
--   2. $\max_{s\in[0,t]}\|H(s)\|\,t\le1/e$ (**corrected**; the paper prints $\ln2$),
--
--   then $\bigl\|U(t)-\sum_{k=0}^K(-i)^kD_k\bigr\|\le\epsilon_1$ in spectral norm.
--
--   Differences from the source:
--   - correction: condition 2: max_s ‖H(s)‖t ≤ ln 2 → maxNorm H t * t ≤ exp(−1), i.e. max_s ‖H(s)‖t ≤ 1/e; reason: false as printed: N = 1, H ≡ ln 2, t = 1, ε1 = 0.048 gives K = ⌈1.877⌉ = 2 and |e^{−i ln 2} − (1 − i ln 2 − (ln 2)²/2)| = 0.0550 > 0.048; the proof (p. 18, before (A4)) uses max_s‖H(s)‖te ≤ 1, which is exactly the corrected condition (e ln 2 ≈ 1.88 > 1)
--   - encoding: ε1 ∈ [0, 2^{−e}] → 0 < ε1 ≤ 2^{−e}; reason: at ε1 = 0 the K-formula ln(1/ε1) is undefined; excluding it removes only the undefined case
--   - reading: T[e^{−i∫_0^t H(s)ds}], the propagator of i∂_tψ = H(t)ψ (Eqs. (5)–(7)) → U t for any U with U 0 = 1 and HasDerivWithinAt U (−i·H s·U s) (Icc 0 t) s for every s ∈ [0, t] (IsPropagatorOn); reason: Eq. (5) defines T e^{…} as the time-evolution operator of the Schrödinger equation; for H continuous on [0, t] the linear ODE has exactly one solution on [0, t], so quantifying over it is the same operator
--   - reading: max_s ‖H(s)‖ → maxNorm H t = sSup {‖H s‖ : s ∈ [0, t]}; reason: H is only given (differentiable) on [0, t]; it is continuous there, so the set is nonempty and bounded and the sup is the attained maximum
--   - encoding: D_k = (1/k!)∫_0^t⋯∫_0^t T[H(t_k)⋯H(t_1)] d^k t → dysonTerm H k t: D_0 = 1, D_{k+1}(τ) = ∫_0^τ H(s) D_k(s) ds; reason: the time-ordered integral over the cube [0, t]^k divided by k! is the integral of H(t_k)⋯H(t_1) over the ordered simplex 0 ≤ t_1 ≤ ⋯ ≤ t_k ≤ t (p. 3), which the iterated integrals compute
--   - encoding: spectral norm ‖·‖ (p. 3) → Mathlib's L2 operator norm on Matrix (Fin N) (Fin N) ℂ (open scoped Matrix.Norms.L2Operator); reason: the same norm; Lean convention
--   - encoding: H on the domain [0, t] → t : ℝ with 0 ≤ t; reason: the interval [0, t] presupposes t ≥ 0
-- source:
--   Low, Wiebe, Hamiltonian Simulation in the Interaction Picture, arXiv:1805.00675v2, Lemma 11 (p. 17)

import Mathlib
import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson

open scoped Matrix.Norms.L2Operator

namespace InteractionPictureSim

/-- **Lemma 11** (Appendix A, p. 17), corrected: `max_s ‖H(s)‖ t ≤ 1/e` in place of the printed
`ln 2` (false as printed). Let `H : ℝ → ℂ^{N×N}` be differentiable on `[0, t]`, `t ≥ 0`, and let
`U` be the time-ordered exponential `T e^{−i∫_0^s H}` on `[0, t]` (`U 0 = 1`, `U' = −iHU`). For every
`ε₁ ∈ (0, 2^{−e}]`, if `max_{s∈[0,t]} ‖H(s)‖ · t ≤ 1/e` and the integer `K` satisfies
`K ≥ ⌈−1 + 2 ln(1/ε₁) / (ln ln(1/ε₁) + 1)⌉`, then
`‖U(t) − Σ_{k=0}^K (−i)^k D_k‖ ≤ ε₁` in spectral norm. -/
theorem lemma_11 {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (ht : 0 ≤ t)
    (hH : DifferentiableOn ℝ H (Set.Icc 0 t)) (U : ℝ → Mat N) (hU : IsPropagatorOn H t U)
    (ε₁ : ℝ) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ (2 : ℝ) ^ (-Real.exp 1))
    (hαt : maxNorm H t * t ≤ Real.exp (-1))
    (K : ℕ) (hK : ⌈-1 + 2 * Real.log (1 / ε₁) / (Real.log (Real.log (1 / ε₁)) + 1)⌉ ≤ (K : ℤ)) :
    ‖U t - ∑ k ∈ Finset.range (K + 1), (-Complex.I) ^ k • dysonTerm H k t‖ ≤ ε₁ := by sorry

end InteractionPictureSim
