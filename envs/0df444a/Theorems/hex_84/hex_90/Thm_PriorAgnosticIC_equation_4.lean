-- Prove2me | Theorems.hex_84.hex_90.Thm_PriorAgnosticIC_equation_4
-- name    : PriorAgnosticIC.equation_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:46.145746+00:00
-- url     : https://prove2.me/theorems/8490c4b8-6d31-5c9c-a25c-163b81d59dc0
-- title:
--   Section 5, equation (4) — $\Psi_{\max}(U_{s,L})=\frac{L-1}2$, $\Phi(U_{s,L})=\frac{L^2-1}{3L}$, $\|U_{s,L}\|_2^2=\frac1L$
-- statement:
--   For the uniform temporal belief $U_{s,L}$ on $\{s,s+1,\dots,s+L-1\}\subseteq[T]$ with $L\ge1$: $\Psi_{\max}(U_{s,L})=\frac{L-1}{2}$, $\Phi(U_{s,L})=\frac{L^2-1}{3L}$ and $\|U_{s,L}\|_2^2=W_2(U_{s,L})=\frac1L$.
--
--   Differences from the source:
--   - encoding: U_{s,L} a distribution on time-steps {s, …, s+L−1} of [T] → hypotheses 1 ≤ L, 1 ≤ s, s + L − 1 ≤ T; reason: exactly the cases in which U_{s,L} ∈ Δ([T]) is defined
--   - encoding: rounds t ∈ [T] = {1, …, T} → rounds t : Fin T = {0, …, T−1}; reason: index shift; only differences |t − s| and the order enter
-- source:
--   Ramalingam, Bastani, Roth, Prior-Agnostic Incentive-Compatible Exploration, arXiv:2602.20465v1, Section 5, equation (4), p. 19 (PDF 19)

import Mathlib
import Definitions.hex_11.hex_b8.Def_PriorAgnosticIC_psiMax
import Definitions.hex_04.hex_ab.Def_PriorAgnosticIC_uniformWindow

set_option autoImplicit false

namespace PriorAgnosticIC

/-- **Equation (4).** For the uniform temporal belief `U_{s,L}` on the window
`{s, …, s+L−1} ⊆ [T]` (`L ≥ 1`):
`Ψ_max(U_{s,L}) = (L − 1)/2`, `Φ(U_{s,L}) = (L² − 1)/(3L)` and `‖U_{s,L}‖₂² = W_2(U_{s,L}) = 1/L`.

arXiv:2602.20465v1, Section 5, equation (4), p. 19 (PDF 19). -/
theorem equation_4 (T s L : ℕ) (hL : 1 ≤ L) (hs : 1 ≤ s) (hsT : s + L - 1 ≤ T) :
    psiMax (uniformWindow T s L) = ((L : ℝ) - 1) / 2 ∧
      phiD (uniformWindow T s L) = ((L : ℝ) ^ 2 - 1) / (3 * (L : ℝ)) ∧
      W2 (uniformWindow T s L) = 1 / (L : ℝ) := by sorry

end PriorAgnosticIC
