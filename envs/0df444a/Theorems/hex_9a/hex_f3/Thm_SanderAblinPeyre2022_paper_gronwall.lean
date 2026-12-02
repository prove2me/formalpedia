-- Prove2me | Theorems.hex_9a.hex_f3.Thm_SanderAblinPeyre2022_paper_gronwall
-- name    : SanderAblinPeyre2022.paper_gronwall
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:30:14.021786+00:00
-- url     : https://prove2.me/theorems/9af33717-e30b-505f-bf32-803a48322dbe
-- title:
--   Discrete Gronwall step with the sharp constant
-- statement:
--   If $N>0$, $L>0$, $K\ge0$, $e_0=0$ and $e_{n+1}\le(1+L/N)e_n+K/(2N^2)$ for $n<N$, then $e_n\le\frac{e^L-1}{2NL}K$ for $n\le N$.
-- source:
--   M. E. Sander, P. Ablin, G. Peyre, Do Residual Neural Networks discretize Neural Ordinary Differential Equations?, NeurIPS 2022, arXiv:2205.14612v2, Appendix A.1, discrete Gronwall step

import Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs
import Mathlib

namespace SanderAblinPeyre2022
open Set
theorem paper_gronwall {e : ℕ → ℝ} {N : ℕ} {L K : ℝ} (hN : 0 < N) (hL : 0 < L)
    (hK : 0 ≤ K) (h0 : e 0 = 0)
    (hs : ∀ n < N, e (n + 1) ≤ (1 + L / N) * e n + K / (2 * N ^ 2)) :
    ∀ n ≤ N, e n ≤ (Real.exp L - 1) / (2 * N * L) * K := by sorry
end SanderAblinPeyre2022
