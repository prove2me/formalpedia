-- Prove2me | Theorems.hex_d9.hex_4f.Thm_ChanTomoPT_lemma_5_9
-- name    : ChanTomoPT.lemma_5_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:54:38.710285+00:00
-- url     : https://prove2.me/theorems/d94f1015-9175-59e0-a7ce-69d30db96875
-- title:
--   Lemma 5.9 — √(2/(r−η))-Lipschitz, E tr|F|² ≥ 1/(r−η), E tr|F|⁴ ≤ 64/(r−η)³
-- statement:
--   For $U_x,U_y\in\mathbb U_{r-\eta}$ let $F(U_x,U_y)=\frac1{r-\eta}\operatorname{tr}_{anc}(|W_0\rangle\!\rangle(\langle\!\langle U_x\Delta|-\langle\!\langle U_y\Delta|))$. Then $f=\|F\|_1$ is $\sqrt{2/(r-\eta)}$-Lipschitz, $\mathbb E[\operatorname{tr}|F|^2]\ge1/(r-\eta)$ and $\mathbb E[\operatorname{tr}|F|^4]\le64/(r-\eta)^3$.
--
--   Differences from the source:
--   - reading: the Section 5.2 construction with its standing assumptions → d2 ≥ 2, d1 < r d2 < d1 + r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: stated inside a theorem proof without hypotheses → ε ≤ 1/160 (Theorem 5.7); reason: a lemma stated inside a proof inherits that theorem's hypotheses
--   - encoding: Lipschitz with respect to the ℓ2-sum of Frobenius norms → PairLipschitz L f; reason: definition written out on unitary pairs
--   - encoding: E[tr|F|⁴] ≤ bound → integrability of the fourth moment plus the Bochner integral bound; reason: excludes the junk value 0 of a non-integrable Bochner integral (trap 2)
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.9, p. 50

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_e4.hex_b9.Def_ChanTomoPT_Sec52
import Definitions.hex_32.hex_28.Def_ChanTomoPT_HaarPair

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.9** (arXiv:2604.17369v2, Lemma 5.9, p. 50; inside the proof of Lemma 5.8, carrying
Theorem 5.7's `ε ≤ 1/160`). For `U_x, U_y ∈ U_{r−η}` let
`F(U_x, U_y) = (1/(r−η)) tr_anc(|W₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))` (`F59`). Then `f = ‖F‖₁` is
`√(2/(r−η))`-Lipschitz with respect to the `ℓ₂`-sum of the Frobenius norms, and for independent
Haar-random `U_x, U_y ∼ U_{r−η}`, `E[tr(|F|²)] ≥ 1/(r−η)` and `E[tr(|F|⁴)] ≤ 64/(r−η)³` (the
fourth moment is integrable).

The §5.2 regime (`d2 > 1`, `d1 < r d2 < d1 + r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` (§5.2.1) are hypotheses; `κ = (r d2 − d1)/d1`, `η = d1 − r⌊d1/r⌋`. -/
theorem lemma_5_9 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 < r * d2)
    (hhi : r * d2 < d1 + r) (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ 1 / 160) :
    PairLipschitz (Real.sqrt (2 / ((r - eta52 d1 r : ℕ) : ℝ))) (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ =>
        WildeQIT.traceNorm (F59 d1 d2 r ε Ux Uy)) ∧
      1 / ((r - eta52 d1 r : ℕ) : ℝ) ≤ haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsSq (F59 d1 d2 r ε Ux Uy)) ∧
      HaarPairIntegrable (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsFourth (F59 d1 d2 r ε Ux Uy)) ∧
      haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (r - eta52 d1 r)) ℂ => trAbsFourth (F59 d1 d2 r ε Ux Uy)) ≤ 64 / ((r - eta52 d1 r : ℕ) : ℝ) ^ 3 := by sorry

end ChanTomoPT
