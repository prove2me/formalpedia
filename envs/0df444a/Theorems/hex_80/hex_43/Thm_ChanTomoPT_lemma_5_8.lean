-- Prove2me | Theorems.hex_80.hex_43.Thm_ChanTomoPT_lemma_5_8
-- name    : ChanTomoPT.lemma_5_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:38.61711+00:00
-- url     : https://prove2.me/theorems/80436e7f-75a9-50c3-9c29-f6bd82b6a8d3
-- title:
--   Lemma 5.8 — exp((rd2−d1)²/4801) unitaries with (1/(r−η))‖tr_anc(|W₀⟩⟩(⟨⟨U_xΔ|−⟨⟨U_yΔ|))‖₁ ≥ 1/80
-- statement:
--   There is a finite $M\subseteq\mathbb U_{r-\eta}$ with $|M|\ge\exp((rd_2-d_1)^2/4801)$ such that $\frac1{r-\eta}\|\operatorname{tr}_{anc}(|W_0\rangle\!\rangle(\langle\!\langle U_x\Delta|-\langle\!\langle U_y\Delta|))\|_1\ge1/80$ for $U_x\ne U_y\in M$.
--
--   Differences from the source:
--   - reading: the Section 5.2 construction with its standing assumptions → d2 ≥ 2, d1 < r d2 < d1 + r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: stated inside a theorem proof without hypotheses → ε ≤ 1/160 (Theorem 5.7); reason: a lemma stated inside a proof inherits that theorem's hypotheses
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.8, p. 49

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_e4.hex_b9.Def_ChanTomoPT_Sec52

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.8** (arXiv:2604.17369v2, Lemma 5.8, p. 49; inside the proof of Theorem 5.7, carrying
its `ε ≤ 1/160`). There is a finite `M ⊆ U_{r−η}` with `|M| ≥ exp((r d2 − d1)² / 4801)` such that
for all `U_x ≠ U_y ∈ M`, `(1/(r−η)) ‖tr_anc(|W₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))‖₁ ≥ 1/80` (100), with
`W₀ = √(1−ε²) ∑_{i ≤ r−η} |i⟩_anc ⊗ |1⟩_B ⟨i|_A` (p. 49).

The §5.2 regime (`d2 > 1`, `d1 < r d2 < d1 + r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` (§5.2.1) are hypotheses; `κ = (r d2 − d1)/d1`, `η = d1 − r⌊d1/r⌋`. -/
theorem lemma_5_8 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2)
    (hhi : r * d2 < d1 + r) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ 1 / 160) :
    ∃ M : Finset (Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ),
      Real.exp ((((r * d2 : ℕ) : ℝ) - d1) ^ 2 / 4801) ≤ M.card ∧
      ∀ Ux ∈ M, ∀ Uy ∈ M, Ux ≠ Uy → (1 : ℝ) / 80 ≤
        WildeQIT.traceNorm (trAncDiff (W0_52 d1 d2 r ε) (UDelta52 d1 d2 r Ux)
          (UDelta52 d1 d2 r Uy)) / ((r - eta52 d1 r : ℕ) : ℝ) := by sorry

end ChanTomoPT
