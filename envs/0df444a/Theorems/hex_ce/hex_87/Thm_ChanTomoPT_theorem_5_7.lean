-- Prove2me | Theorems.hex_ce.hex_87.Thm_ChanTomoPT_theorem_5_7
-- name    : ChanTomoPT.theorem_5_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:55:12.69382+00:00
-- url     : https://prove2.me/theorems/ce872491-66e5-5f50-b67f-f0a63084a801
-- title:
--   Theorem 5.7 — a Section 5.2 packing net of size exp((rd2−d1)²/4801) with diamond distance ≥ ε/80
-- statement:
--   Suppose $\varepsilon\le1/160$. There is a finite $N\subseteq\{V_{\varepsilon,U}\mid U\in\mathbb U_{r-\eta}\}$ with $|N|\ge\exp((rd_2-d_1)^2/4801)$ such that $\|\mathcal E_x-\mathcal E_y\|_\diamond\ge\varepsilon/80$ for $V_x\ne V_y\in N$.
--
--   Differences from the source:
--   - reading: the Section 5.2 construction with its standing assumptions → d2 ≥ 2, d1 < r d2 < d1 + r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - encoding: finite subset N of {V_{ε,U}} → a Finset of matrices each equal to some V_{ε,U}; reason: Lean encoding
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 5.7, p. 49

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_e4.hex_b9.Def_ChanTomoPT_Sec52

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 5.7** (arXiv:2604.17369v2, Theorem 5.7, p. 49). Suppose `ε ≤ 1/160`. There is a finite
subset `N` of `{V_{ε,U} | U ∈ U_{r−η}}` (Eq. (83)) with `|N| ≥ exp((r d2 − d1)² / 4801)` such that
for all `V_x ≠ V_y ∈ N`, with `E_x = tr_anc(V_x(·)V_x†)`, `E_y = tr_anc(V_y(·)V_y†)`,
`‖E_x − E_y‖_⋄ ≥ ε / 80`.

The §5.2 regime (`d2 > 1`, `d1 < r d2 < d1 + r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` (§5.2.1) are hypotheses; `κ = (r d2 − d1)/d1`, `η = d1 − r⌊d1/r⌋`. -/
theorem theorem_5_7 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2)
    (hhi : r * d2 < d1 + r) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ 1 / 160) :
    ∃ N : Finset (Matrix (Fin d2 × Fin r) (Fin d1) ℂ),
      (∀ V ∈ N, ∃ U : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ, V = V52 d1 d2 r ε U) ∧
      Real.exp ((((r * d2 : ℕ) : ℝ) - d1) ^ 2 / 4801) ≤ N.card ∧
      ∀ Vx ∈ N, ∀ Vy ∈ N, Vx ≠ Vy → ε / 80 ≤ diamondDist (contract Vx) (contract Vy) := by sorry

end ChanTomoPT
