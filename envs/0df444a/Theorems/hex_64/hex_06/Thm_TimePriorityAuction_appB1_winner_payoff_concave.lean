-- Prove2me | Theorems.hex_64.hex_06.Thm_TimePriorityAuction_appB1_winner_payoff_concave
-- name    : TimePriorityAuction.appB1_winner_payoff_concave
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:05.492675+00:00
-- url     : https://prove2.me/theorems/640644fb-073b-5a55-a064-94a947e09d61
-- title:
--   Appendix B.1 — the multi-winner winner payoff is concave in own effort, strictly when (K_{−w}, K_l) ≠ (0, 0)
-- statement:
--   Appendix B.1 (arXiv:2512.10094v3, p. 52). Let $V,C>0$, $\tau\ge0$, $K_{-w},K_l\ge0$. The winner payoff $u(x)=V\frac x{K_w}(1-\frac{K_l}Ke^{-\tau K_w})-Cx$, with $K_w=K_{-w}+x$ and $K=K_l+K_{-w}+x$, is concave in $x$ on $\{x\ge0: K_w>0\}$, and strictly concave there if $(K_{-w},K_l)\ne(0,0)$.
--
--   Differences from the source:
--   - generalization: τ = λT with λ, T > 0 (p. 40) → τ ≥ 0; reason: the proof uses only e^t ≥ 1 + t for t ≥ 0; τ > 0 is a special case
--   - reading: u(i)_w(x; a, L) with unused a and L → the payoff as a function of x with parameters K_{−w}, K_l; reason: the displayed formula uses K_l; L is K_l
--   - encoding: concave in k(i)_w (domain left implicit) → ConcaveOn / StrictConcaveOn on {x | 0 ≤ x ∧ 0 < K_{−w} + x}; reason: the strictness clause assumes K_w > 0; at K_w = 0 the ratio x/K_w is undefined
-- source:
--   arXiv:2512.10094v3, Appendix B.1, p. 52

import Mathlib


set_option autoImplicit false

namespace TimePriorityAuction

/-- **Appendix B.1, concavity of the multi-winner winner payoff** (arXiv:2512.10094v3, p. 52).
With `τ = λT ≥ 0`, the other winners' total effort `K_{−w} ≥ 0` and the losers' total `K_l ≥ 0`,
the winner payoff `u(x) = V (x / K_w)(1 − (K_l / K) e^{−τ K_w}) − C x`, `K_w = K_{−w} + x`,
`K = K_l + K_{−w} + x`, is concave in `x` on `{x ≥ 0 | K_w > 0}`, and strictly concave there when
`(K_{−w}, K_l) ≠ (0, 0)`. Atoms: (concave) and (strict). -/
theorem appB1_winner_payoff_concave (V C τ Km Kl : ℝ) (hV : 0 < V) (hC : 0 < C) (hτ : 0 ≤ τ)
    (hKm : 0 ≤ Km) (hKl : 0 ≤ Kl) :
    ConcaveOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < Km + x}
        (fun x => V * (x / (Km + x) * (1 - Kl / (Kl + Km + x) * Real.exp (-(τ * (Km + x))))) -
          C * x) ∧
      ((Km, Kl) ≠ (0, 0) →
        StrictConcaveOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < Km + x}
          (fun x => V * (x / (Km + x) * (1 - Kl / (Kl + Km + x) * Real.exp (-(τ * (Km + x))))) -
            C * x)) := by sorry

end TimePriorityAuction
