-- Prove2me | Theorems.hex_a2.hex_9b.Thm_ChanTomoPT_theorem_5_16
-- name    : ChanTomoPT.theorem_5_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:59:15.808412+00:00
-- url     : https://prove2.me/theorems/a29b9909-f890-5159-a72d-160d5d9837e3
-- title:
--   Theorem 5.16 — a Section 5.4 packing net of size exp(rd1d2/307201) with Choi distance ≥ ε/2000
-- statement:
--   Suppose $\varepsilon\le1/4000$. There is a finite $N\subseteq\{V_{\varepsilon,U}\mid U\in\mathbb U_{r(d_2-\chi)}\}$ (Eq. (142)) with $|N|\ge\exp(rd_1d_2/307201)$ such that $\frac1{d_1}\|C_{\mathcal E_x}-C_{\mathcal E_y}\|_1\ge\varepsilon/2000$ for $V_x\ne V_y\in N$.
--
--   Differences from the source:
--   - reading: the Section 5.4 construction with its standing assumptions → d2 ≥ 2, d1 + r ≤ r d2, d1 < r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: a Kraus family {K_i} given by Lemma 7.5 → stated for every family satisfying (141); reason: the proof uses only (141)
--   - reading: isometry Δ fixed arbitrarily → stated for every isometry Δ; reason: the page fixes an arbitrary one; the claim holds for each
--   - encoding: finite subset N of {V_{ε,U}} → a Finset of matrices each equal to some V_{ε,U}; reason: Lean encoding
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 5.16, p. 61

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_21.hex_8a.Def_ChanTomoPT_Sec54
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 5.16** (arXiv:2604.17369v2, Theorem 5.16, p. 61). Suppose `ε ≤ 1/4000`. There is a
finite subset `N` of `{V_{ε,U} | U ∈ U_{r(d2−χ)}}` (Eq. (142)) with `|N| ≥ exp(r d1 d2 / 307201)`
such that for all `V_x ≠ V_y ∈ N`, with `E_x = tr_anc(V_x(·)V_x†)`, `E_y = tr_anc(V_y(·)V_y†)`,
`(1/d1) ‖C_{E_x} − C_{E_y}‖₁ ≥ ε / 2000`.

The §5.4 regime (`d2 > 1`, `d1 + r ≤ r d2`, `d1 < r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` are hypotheses; `χ = ⌈r/d1⌉`; `{K_i}` is any family satisfying (141) (Lemma 7.5 supplies one; `V₀ = ∑_i |i⟩_anc ⊗ K_i`) and `Δ : H_A → H_B[χ+1 : d2] ⊗ H_anc` any isometry (the page fixes an arbitrary one); `U` ranges over `U_{r(d2−χ)}`. -/
theorem theorem_5_16 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hd2 : 2 ≤ d2) (hlo : d1 + r ≤ r * d2) (hrd : d1 < r)
    (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (K : Fin r → Matrix (Fin (chi54 d1 r)) (Fin d1) ℂ) (hK : IsKraus141 d1 r (chi54 d1 r) ε K)
    (Δ : Matrix (Fin (d2 - chi54 d1 r) × Fin r) (Fin d1) ℂ) (hΔ : IsIsometry Δ) (hε : ε ≤ 1 / 4000) :
    ∃ N : Finset (Matrix (Fin d2 × Fin r) (Fin d1) ℂ),
      (∀ V ∈ N, ∃ U : Matrix.unitaryGroup (Fin (d2 - chi54 d1 r) × Fin r) ℂ, V = V54 (d2 := d2) ε K Δ U) ∧
      Real.exp ((r : ℝ) * d1 * d2 / 307201) ≤ N.card ∧
      ∀ Vx ∈ N, ∀ Vy ∈ N, Vx ≠ Vy → ε / 2000 ≤ choiDist (contract Vx) (contract Vy) := by sorry

end ChanTomoPT
