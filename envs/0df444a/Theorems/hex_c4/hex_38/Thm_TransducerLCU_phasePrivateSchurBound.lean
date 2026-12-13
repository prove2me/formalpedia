-- Prove2me | Theorems.hex_c4.hex_38.Thm_TransducerLCU_phasePrivateSchurBound
-- name    : TransducerLCU.phasePrivateSchurBound
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-13T14:25:26.804987+00:00
-- url     : https://prove2.me/theorems/c438fb7e-bcd6-50a3-a630-f799187ef74e
-- title:
--   Private inverse bound from a Hermitian Schur complement
-- statement:
--   Let $H,T$ be square matrices and let $E,F$ be the rectangular blocks compatible with them. Suppose $R=(I-T)^{-1}$ exists, $c\ge1$, $\|R\|\le c$, $\|ER\|,\|RF\|\le\sqrt c$, and $Z=H+ERF$ is Hermitian. Then the phase-modified private block satisfies
--   $$
--   I-\begin{bmatrix}iH&iE\\ F&T\end{bmatrix}\ \text{is invertible},\qquad
--   \left\|\left(I-\begin{bmatrix}iH&iE\\ F&T\end{bmatrix}\right)^{-1}\right\|\le6c .
--   $$
--   The estimate isolates the matrix argument after the slot sector has been eliminated.
-- source:
--   Auxiliary statement for arXiv:2609.40073v1, Sections 3 and 4.

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.phasePrivateSchurBound
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (H : Matrix A A ℂ) (E : Matrix A B ℂ) (F : Matrix B A ℂ) (T : Matrix B B ℂ)
    (c : ℝ) (hc : 1 ≤ c) (hT : IsUnit (1 - T))
    (hR : ‖(1 - T)⁻¹‖ ≤ c) (hE : ‖E * (1 - T)⁻¹‖ ≤ Real.sqrt c)
    (hF : ‖(1 - T)⁻¹ * F‖ ≤ Real.sqrt c)
    (hH : (H + E * (1 - T)⁻¹ * F).IsHermitian) :
    let T' := Matrix.fromBlocks (Complex.I • H) (Complex.I • E) F T
    IsUnit (1 - T') ∧ ‖(1 - T')⁻¹‖ ≤ 6 * c := by sorry
