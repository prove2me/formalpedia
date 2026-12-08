-- Prove2me | Theorems.hex_a0.hex_c8.Thm_ChanTomoPT_theorem_5_4
-- name    : ChanTomoPT.theorem_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:22.659887+00:00
-- url     : https://prove2.me/theorems/a0c8969d-e173-537f-8a57-01deffdef015
-- title:
--   Theorem 5.4 — a Section 5.2 packing net of size exp(κ²(rd2−d1)²/480001) with Choi distance ≥ κ^{3/2}ε/4600
-- statement:
--   With $\kappa=(rd_2-d_1)/d_1$, suppose $\varepsilon\le\kappa^{3/2}/9200$. There is a finite $N\subseteq\{V_{\varepsilon,U}\mid U\in\mathbb U_{r-\eta}\}$ (Eq. (83)) with $|N|\ge\exp(\kappa^2(rd_2-d_1)^2/480001)$ such that $\frac1{d_1}\|C_{\mathcal E_x}-C_{\mathcal E_y}\|_1\ge\kappa^{3/2}\varepsilon/4600$ for $V_x\ne V_y\in N$.
--
--   Differences from the source:
--   - reading: the Section 5.2 construction with its standing assumptions → d2 ≥ 2, d1 < r d2 < d1 + r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - encoding: finite subset N of {V_{ε,U}} → a Finset of matrices each equal to some V_{ε,U}; reason: Lean encoding
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 5.4, p. 45

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_e4.hex_b9.Def_ChanTomoPT_Sec52

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 5.4** (arXiv:2604.17369v2, Theorem 5.4, p. 45). With `κ = (r d2 − d1)/d1`, suppose
`ε ≤ κ^{3/2}/9200`. There is a finite subset `N` of `{V_{ε,U} | U ∈ U_{r−η}}` (Eq. (83)) with
`|N| ≥ exp(κ² (r d2 − d1)² / 480001)` such that for all `V_x ≠ V_y ∈ N`, with
`E_x = tr_anc(V_x(·)V_x†)`, `E_y = tr_anc(V_y(·)V_y†)`,
`(1/d1) ‖C_{E_x} − C_{E_y}‖₁ ≥ κ^{3/2} ε / 4600`.

The §5.2 regime (`d2 > 1`, `d1 < r d2 < d1 + r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` (§5.2.1) are hypotheses; `κ = (r d2 − d1)/d1`, `η = d1 − r⌊d1/r⌋`. -/
theorem theorem_5_4 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2)
    (hhi : r * d2 < d1 + r) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ kappa d1 d2 r ^ (3 / 2 : ℝ) / 9200) :
    ∃ N : Finset (Matrix (Fin d2 × Fin r) (Fin d1) ℂ),
      (∀ V ∈ N, ∃ U : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ, V = V52 d1 d2 r ε U) ∧
      Real.exp (kappa d1 d2 r ^ 2 * (((r * d2 : ℕ) : ℝ) - d1) ^ 2 / 480001) ≤ N.card ∧
      ∀ Vx ∈ N, ∀ Vy ∈ N, Vx ≠ Vy →
        kappa d1 d2 r ^ (3 / 2 : ℝ) / 4600 * ε ≤ choiDist (contract Vx) (contract Vy) := by sorry

end ChanTomoPT
