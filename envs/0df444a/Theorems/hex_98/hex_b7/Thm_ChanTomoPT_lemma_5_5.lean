-- Prove2me | Theorems.hex_98.hex_b7.Thm_ChanTomoPT_lemma_5_5
-- name    : ChanTomoPT.lemma_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:30.744688+00:00
-- url     : https://prove2.me/theorems/98b7bca5-e881-5f8d-97d4-9735ba496f50
-- title:
--   Lemma 5.5 — exp(κ²(rd2−d1)²/480001) unitaries with (1/d1)‖tr_anc(|V̂₀⟩⟩(⟨⟨U_xΔ|−⟨⟨U_yΔ|))‖₁ ≥ κ^{3/2}/4600
-- statement:
--   There is a finite $M\subseteq\mathbb U_{r-\eta}$ with $|M|\ge\exp(\kappa^2(rd_2-d_1)^2/480001)$ such that for $U_x\ne U_y\in M$, $\frac1{d_1}\|\operatorname{tr}_{anc}((|V_0\rangle\!\rangle+|V_0'\rangle\!\rangle)(\langle\!\langle U_x\Delta|-\langle\!\langle U_y\Delta|))\|_1\ge\kappa^{3/2}/4600$.
--
--   Differences from the source:
--   - reading: the Section 5.2 construction with its standing assumptions → d2 ≥ 2, d1 < r d2 < d1 + r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: stated inside a theorem proof without hypotheses → ε ≤ κ^{3/2}/9200 (Theorem 5.4); reason: a lemma stated inside a proof inherits that theorem's hypotheses
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.5, p. 46

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_e4.hex_b9.Def_ChanTomoPT_Sec52

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.5** (arXiv:2604.17369v2, Lemma 5.5, p. 46; inside the proof of Theorem 5.4, whose
hypothesis `ε ≤ κ^{3/2}/9200` it carries). There is a finite `M ⊆ U_{r−η}` with
`|M| ≥ exp(κ² (r d2 − d1)² / 480001)` such that for all `U_x ≠ U_y ∈ M`
`(1/d1) ‖tr_anc((|V₀⟩⟩ + |V₀′⟩⟩)(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))‖₁ ≥ κ^{3/2} / 4600` (84).

The §5.2 regime (`d2 > 1`, `d1 < r d2 < d1 + r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` (§5.2.1) are hypotheses; `κ = (r d2 − d1)/d1`, `η = d1 − r⌊d1/r⌋`. -/
theorem lemma_5_5 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2)
    (hhi : r * d2 < d1 + r) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ kappa d1 d2 r ^ (3 / 2 : ℝ) / 9200) :
    ∃ M : Finset (Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ),
      Real.exp (kappa d1 d2 r ^ 2 * (((r * d2 : ℕ) : ℝ) - d1) ^ 2 / 480001) ≤ M.card ∧
      ∀ Ux ∈ M, ∀ Uy ∈ M, Ux ≠ Uy → kappa d1 d2 r ^ (3 / 2 : ℝ) / 4600 ≤
        WildeQIT.traceNorm (trAncDiff (V0_52 d1 d2 r ε + V0p_52 d1 d2 r) (UDelta52 d1 d2 r Ux)
          (UDelta52 d1 d2 r Uy)) / d1 := by sorry

end ChanTomoPT
