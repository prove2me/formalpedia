-- Prove2me | Theorems.hex_4a.hex_b2.Thm_GaussFlowTest_proposition_D_16
-- name    : GaussFlowTest.proposition_D_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:15.114002+00:00
-- url     : https://prove2.me/theorems/4ab28228-64c3-5755-aae0-93c7fdae35b8
-- title:
--   Proposition D.16 — implementation error $\|\tilde E-E\|\le\xi<(L-\mathcal U)/2$: shifted rejection windows and $q\lceil8(L-\xi)(L-\mathcal U-2\xi)^{-2}\log(2/\delta)\rceil$ copies
-- statement:
--   Let $0\le E,\tilde E\le I$ be the ideal and implemented one-block acceptance operators on a Hilbert space with $\|\tilde E-E\|_\infty\le\xi$ (D.166), $\xi\ge0$. For every block density operator $\rho$, $|\mathrm{Tr}[(I-\tilde E)\rho]-\mathrm{Tr}[(I-E)\rho]|\le\xi$, so ideal near rejection $\le\mathcal U$ gives implemented rejection $\le\mathcal U+\xi$ and ideal far rejection $\ge L$ gives $\ge L-\xi$ (D.167). If $0\le\mathcal U<L\le1$, $\xi<(L-\mathcal U)/2$ (D.168) and $0<\delta<1$, the threshold rule at $(L+\mathcal U)/2$ on $M=\lceil8(L-\xi)(L-\mathcal U-2\xi)^{-2}\log(2/\delta)\rceil$ independent blocks has each error at most $\delta/2$ (D.169).
--
--   Differences from the source:
--   - encoding: a density operator $\rho$ and $\mathrm{Tr}[A\rho]$ → a countable spectral mixture $\sum_ip_i|x_i\rangle\langle x_i|$ and $\sum_ip_i\langle x_i,Ax_i\rangle$; reason: every density operator has such a spectral decomposition
--   - encoding: independent repetitions and the copy count $qM$ → binomial sums `thresholdAccept` in the block count $M$; reason: as in Proposition C.1
-- source:
--   arXiv:2609.40270v1, Proposition D.16, p. 44

import Definitions.hex_fe.hex_c3.Def_GaussFlowTest_Testers

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Proposition D.16** (robustness to measurement error), arXiv:2609.40270v1, p. 44.
Let `0 ≤ E, Ẽ ≤ I` be the ideal and implemented one-block acceptance operators with `‖Ẽ − E‖ ≤ ξ`
(D.166). For every block density operator `ρ` the implemented and ideal rejection probabilities
`Tr[(I − ·)ρ]` differ by at most `ξ`, so near inputs (ideal rejection in `[0, 𝒰]`) have implemented
rejection `≤ 𝒰 + ξ` and far inputs (ideal rejection in `[L, 1]`) have `≥ L − ξ` (D.167). If
`ξ < (L − 𝒰)/2` (D.168) and `0 < δ < 1`, repeating the implemented measurement on
`M = ⌈8(L − ξ)/(L − 𝒰 − 2ξ)² log(2/δ)⌉` blocks (D.169) with threshold `(𝒰 + L)/2` has each error at
most `δ/2`.

**Formalization Note.** A density operator is written through its spectral decomposition
`ρ = ∑ᵢ pᵢ |xᵢ⟩⟨xᵢ|` (unit `xᵢ`, `pᵢ ≥ 0`, `∑ pᵢ = 1`, countably many terms), so
`Tr[Aρ] = ∑ᵢ pᵢ ⟨xᵢ, A xᵢ⟩`. -/
theorem proposition_D_16 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (Eid Eimp : E →L[ℂ] E) (h1 : Eid.IsPositive) (h2 : (1 - Eid).IsPositive) (h3 : Eimp.IsPositive)
    (h4 : (1 - Eimp).IsPositive) (ξ : ℝ) (hξ : 0 ≤ ξ) (hnorm : ‖Eimp - Eid‖ ≤ ξ) :
    (∀ (p : ℕ → ℝ) (x : ℕ → E), (∀ i, 0 ≤ p i) → HasSum p 1 → (∀ i, ‖x i‖ = 1) →
      |∑' i, p i * (inner ℂ (x i) ((1 - Eimp) (x i))).re -
        ∑' i, p i * (inner ℂ (x i) ((1 - Eid) (x i))).re| ≤ ξ) ∧
    (∀ (U L : ℝ) (p : ℕ → ℝ) (x : ℕ → E), (∀ i, 0 ≤ p i) → HasSum p 1 → (∀ i, ‖x i‖ = 1) →
      (∑' i, p i * (inner ℂ (x i) ((1 - Eid) (x i))).re ≤ U →
        ∑' i, p i * (inner ℂ (x i) ((1 - Eimp) (x i))).re ≤ U + ξ) ∧
      (L ≤ ∑' i, p i * (inner ℂ (x i) ((1 - Eid) (x i))).re →
        L - ξ ≤ ∑' i, p i * (inner ℂ (x i) ((1 - Eimp) (x i))).re)) ∧
    (∀ U L δ : ℝ, 0 ≤ U → U < L → L ≤ 1 → ξ < (L - U) / 2 → 0 < δ → δ < 1 →
      (∀ r : ℝ, 0 ≤ r → r ≤ U + ξ →
        1 - thresholdAccept ⌈8 * (L - ξ) / (L - U - 2 * ξ) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤
          δ / 2) ∧
      (∀ r : ℝ, L - ξ ≤ r → r ≤ 1 →
        thresholdAccept ⌈8 * (L - ξ) / (L - U - 2 * ξ) ^ 2 * Real.log (2 / δ)⌉₊ ((L + U) / 2) r ≤
          δ / 2)) := by sorry

end GaussFlowTest
