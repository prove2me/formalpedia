-- Prove2me | Theorems.hex_8d.hex_95.Thm_ChanTomoPT_lemma_5_12
-- name    : ChanTomoPT.lemma_5_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:56:30.72592+00:00
-- url     : https://prove2.me/theorems/8d9518e7-edb7-5f7f-9683-76a4ccb0d0ed
-- title:
--   Lemma 5.12 — √(2/d1)-Lipschitz, E tr|F|² ≥ κ/(4r), E tr|F|⁴ ≤ 256/r³ (Section 5.3)
-- statement:
--   For $U_x,U_y\in\mathbb U_{r(d_2-\overline\chi)}$ let $F(U_x,U_y)=\frac1{d_1}\operatorname{tr}_{anc}(|V_0\rangle\!\rangle(\langle\!\langle U_x\Delta|-\langle\!\langle U_y\Delta|))$. Then $f=\|F\|_1$ is $\sqrt{2/d_1}$-Lipschitz, $\mathbb E[\operatorname{tr}|F|^2]\ge\kappa/(4r)$ and $\mathbb E[\operatorname{tr}|F|^4]\le256/r^3$.
--
--   Differences from the source:
--   - reading: the Section 5.3 construction with its standing assumptions → d2 ≥ 2, d1 + r ≤ r d2, r ≤ d1, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: stated inside a theorem proof without hypotheses → ε ≤ κ^{3/2}/25600 (Theorem 5.10); reason: a lemma stated inside a proof inherits that theorem's hypotheses
--   - reading: isometry Δ fixed arbitrarily → stated for every isometry Δ; reason: the page fixes an arbitrary one; the claim holds for each
--   - encoding: Lipschitz with respect to the ℓ2-sum of Frobenius norms → PairLipschitz L f; reason: definition written out on unitary pairs
--   - encoding: E[tr|F|⁴] ≤ bound → integrability of the fourth moment plus the Bochner integral bound; reason: excludes the junk value 0 of a non-integrable Bochner integral (trap 2)
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.12, p. 55

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_94.hex_c2.Def_ChanTomoPT_Sec53
import Definitions.hex_32.hex_28.Def_ChanTomoPT_HaarPair

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.12** (arXiv:2604.17369v2, Lemma 5.12, p. 55; inside the proof of Lemma 5.11, carrying
Theorem 5.10's `ε ≤ κ^{3/2}/25600`). For `U_x, U_y ∈ U_{r(d2−χ̄)}` let
`F(U_x, U_y) = (1/d1) tr_anc(|V₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))` (`F512`). Then `f = ‖F‖₁` is
`√(2/d1)`-Lipschitz with respect to the `ℓ₂`-sum of the Frobenius norms, and for independent
Haar-random `U_x, U_y`, `E[tr(|F|²)] ≥ κ/(4r)` and `E[tr(|F|⁴)] ≤ 256/r³` (the fourth moment is
integrable).

The §5.3 regime (`d2 > 1`, `d1 + r ≤ r d2`, `r ≤ d1`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` are hypotheses; `κ = min{(r d2 − d1)/d1, 1}`, `χ̲ = ⌊d1/r⌋`, `χ̄ = ⌈d1/r⌉`, `ζ = min{χ̲, d2 − χ̄}`; `Δ : H_A[1 : rζ] → H_B[χ̄+1 : d2] ⊗ H_anc` is any isometry (the page fixes an arbitrary one), and `U` ranges over `U_{r(d2−χ̄)}`. -/
theorem lemma_5_12 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hr : 0 < r) (hd2 : 2 ≤ d2) (hlo : d1 + r ≤ r * d2)
    (hrd : r ≤ d1) (h55 : 2 * r ≤ d1 * d2)
    (Δ : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (r * zeta53 d1 d2 r)) ℂ) (hΔ : IsIsometry Δ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (hε : ε ≤ kappa d1 d2 r ^ (3 / 2 : ℝ) / 25600) :
    PairLipschitz (Real.sqrt (2 / d1)) (fun Ux Uy : Matrix.unitaryGroup (Fin (d2 - chiHi d1 r) × Fin r) ℂ =>
        WildeQIT.traceNorm (F512 d1 d2 r ε Δ Ux Uy)) ∧
      kappa d1 d2 r / (4 * r) ≤ haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (d2 - chiHi d1 r) × Fin r) ℂ => trAbsSq (F512 d1 d2 r ε Δ Ux Uy)) ∧
      HaarPairIntegrable (fun Ux Uy : Matrix.unitaryGroup (Fin (d2 - chiHi d1 r) × Fin r) ℂ => trAbsFourth (F512 d1 d2 r ε Δ Ux Uy)) ∧
      haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (d2 - chiHi d1 r) × Fin r) ℂ => trAbsFourth (F512 d1 d2 r ε Δ Ux Uy)) ≤ 256 / (r : ℝ) ^ 3 := by sorry

end ChanTomoPT
