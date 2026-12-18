-- Prove2me | Theorems.hex_6a.hex_fc.Thm_ChaosAutobid_theorem_4_5
-- name    : ChaosAutobid.theorem_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:27.959488+00:00
-- url     : https://prove2.me/theorems/6afcade2-fb74-5b30-9ec1-95dcee52059c
-- title:
--   Theorem 4.5 — on V = [[1,1/k],[1/k,1]] the entropic dynamics (7) recover the Ricker model on the diagonal
-- statement:
--   **Theorem 4.5** (autobidding dynamics subsume the Ricker model). For every $k > 1$, in the instance with two autobidders, two items and $V = \begin{pmatrix}1 & 1/k\\ 1/k & 1\end{pmatrix}$, for every learning rate $\eta > 0$ and every $m > 0$ the update (7) maps $(m, m)$ to $(R(m), R(m))$, where $R(m) = m\exp(\eta(1 - m/k))$ is the Ricker model with intrinsic growth rate $r = \eta$ and carrying capacity $k$.
--
--   Differences from the source:
--   - reading: 'there is an autobidding instance in which the dynamics (7) recover the Ricker model' → for every k > 1 the instance V = [[1, 1/k], [1/k, 1]], every η > 0 and every diagonal profile (m, m), m > 0: the update (7) is (R(m), R(m)) with R the Ricker map (r = η, capacity k); reason: the sentence before the theorem names this instance and r = η; the recursion holds on the invariant diagonal, where u_i(m, m) = 1 − m/k; off the diagonal the coordinates are coupled, so the text's 'without requiring symmetry' is not supported and not claimed
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Chaos in Autobidding Auctions, arXiv:2602.09118v1, Theorem 4.5, p. 19 (PDF 21)

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete

namespace ChaosAutobid

/-- **Theorem 4.5** (autobidding dynamics subsume the Ricker model) (arXiv:2602.09118v1, p. 19,
PDF 21): for every `k > 1`, in the instance with two autobidders, two items and valuation matrix
`V = [[1, 1/k], [1/k, 1]]`, for every learning rate `η > 0` and every `m > 0` the update (7) maps the
diagonal profile `(m, m)` to `(R(m), R(m))`, where `R(m) = m exp(η (1 − m/k))` is the Ricker model
with intrinsic growth rate `r = η` and carrying capacity `k`. -/
theorem theorem_4_5 (k : ℝ) (hk : 1 < k) (η : ℝ) (hη : 0 < η) (m : ℝ) (hm : 0 < m) :
    (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) = fun _ => ricker η k m := by sorry

end ChaosAutobid
