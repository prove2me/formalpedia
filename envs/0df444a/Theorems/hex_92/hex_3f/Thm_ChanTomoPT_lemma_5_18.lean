-- Prove2me | Theorems.hex_92.hex_3f.Thm_ChanTomoPT_lemma_5_18
-- name    : ChanTomoPT.lemma_5_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:56:52.846037+00:00
-- url     : https://prove2.me/theorems/923f7493-1b85-54af-9b2b-cdecbd1b9fec
-- title:
--   Lemma 5.18 — √(2/d1)-Lipschitz, E tr|F|² ≥ 1/r, E tr|F|⁴ ≤ 384/r³ (Section 5.4)
-- statement:
--   For $U_x,U_y\in\mathbb U_{r(d_2-\chi)}$ let $F(U_x,U_y)=\frac1{d_1}\operatorname{tr}_{anc}(|V\rangle\!\rangle(\langle\!\langle U_x\Delta|-\langle\!\langle U_y\Delta|))$ with $V_0=\sqrt{1-\varepsilon^2}V$. Then $f=\|F\|_1$ is $\sqrt{2/d_1}$-Lipschitz, $\mathbb E[\operatorname{tr}|F|^2]\ge1/r$ and $\mathbb E[\operatorname{tr}|F|^4]\le384/r^3$.
--
--   Differences from the source:
--   - reading: the Section 5.4 construction with its standing assumptions → d2 ≥ 2, d1 + r ≤ r d2, d1 < r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: stated inside a theorem proof without hypotheses → ε ≤ 1/4000 (Theorem 5.16); reason: a lemma stated inside a proof inherits that theorem's hypotheses
--   - reading: a Kraus family {K_i} given by Lemma 7.5 → stated for every family satisfying (141); reason: the proof uses only (141)
--   - reading: isometry Δ fixed arbitrarily → stated for every isometry Δ; reason: the page fixes an arbitrary one; the claim holds for each
--   - encoding: Lipschitz with respect to the ℓ2-sum of Frobenius norms → PairLipschitz L f; reason: definition written out on unitary pairs
--   - encoding: E[tr|F|⁴] ≤ bound → integrability of the fourth moment plus the Bochner integral bound; reason: excludes the junk value 0 of a non-integrable Bochner integral (trap 2)
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.18, p. 62

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_21.hex_8a.Def_ChanTomoPT_Sec54
import Definitions.hex_32.hex_28.Def_ChanTomoPT_HaarPair
import Definitions.hex_d8.hex_e9.Def_ChanTomoPT_QChan

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.18** (arXiv:2604.17369v2, Lemma 5.18, p. 62; inside the proof of Lemma 5.17, carrying
Theorem 5.16's `ε ≤ 1/4000`). For `U_x, U_y ∈ U_{r(d2−χ)}` let
`F(U_x, U_y) = (1/d1) tr_anc(|V⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))`, `V` the isometry with `V₀ = √(1−ε²) V`
(`F518`). Then `f = ‖F‖₁` is `√(2/d1)`-Lipschitz with respect to the `ℓ₂`-sum of the Frobenius
norms, and for independent Haar-random `U_x, U_y`, `E[tr(|F|²)] ≥ 1/r` and
`E[tr(|F|⁴)] ≤ 384/r³` (the fourth moment is integrable).

The §5.4 regime (`d2 > 1`, `d1 + r ≤ r d2`, `d1 < r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` are hypotheses; `χ = ⌈r/d1⌉`; `{K_i}` is any family satisfying (141) (Lemma 7.5 supplies one; `V₀ = ∑_i |i⟩_anc ⊗ K_i`) and `Δ : H_A → H_B[χ+1 : d2] ⊗ H_anc` any isometry (the page fixes an arbitrary one); `U` ranges over `U_{r(d2−χ)}`. -/
theorem lemma_5_18 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hd2 : 2 ≤ d2) (hlo : d1 + r ≤ r * d2) (hrd : d1 < r)
    (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (K : Fin r → Matrix (Fin (chi54 d1 r)) (Fin d1) ℂ) (hK : IsKraus141 d1 r (chi54 d1 r) ε K)
    (Δ : Matrix (Fin (d2 - chi54 d1 r) × Fin r) (Fin d1) ℂ) (hΔ : IsIsometry Δ) (hε : ε ≤ 1 / 4000) :
    PairLipschitz (Real.sqrt (2 / d1)) (fun Ux Uy : Matrix.unitaryGroup (Fin (d2 - chi54 d1 r) × Fin r) ℂ =>
        WildeQIT.traceNorm (F518 (d2 := d2) ε K Δ Ux Uy)) ∧
      1 / (r : ℝ) ≤ haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (d2 - chi54 d1 r) × Fin r) ℂ => trAbsSq (F518 (d2 := d2) ε K Δ Ux Uy)) ∧
      HaarPairIntegrable (fun Ux Uy : Matrix.unitaryGroup (Fin (d2 - chi54 d1 r) × Fin r) ℂ => trAbsFourth (F518 (d2 := d2) ε K Δ Ux Uy)) ∧
      haarPairExp (fun Ux Uy : Matrix.unitaryGroup (Fin (d2 - chi54 d1 r) × Fin r) ℂ => trAbsFourth (F518 (d2 := d2) ε K Δ Ux Uy)) ≤
        384 / (r : ℝ) ^ 3 := by sorry

end ChanTomoPT
