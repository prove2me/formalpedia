-- Prove2me | Theorems.hex_ba.hex_d4.Thm_IDPDilation_theorem_21_shifted_reformulation
-- name    : IDPDilation.theorem_21_shifted_reformulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:34:03.346132+00:00
-- url     : https://prove2.me/theorems/bad4d230-89c4-5058-b730-14fa7cd60d26
-- title:
--   Integral global variables for (25): $y=Y_Zx_Z\in\mathbb Z^k$ and the continuous part sees the shifted right-hand side $b^*-y$ (proof of Lig26 Theorem 21)
-- statement:
--   Let $X_R\in\mathbb R^{m_R\times n_R}$, $Y_R\in\mathbb R^{k\times n_R}$, $Y_Z\in\mathbb Z^{k\times n_Z}$, $X_Z\in\mathbb Z^{m_Z\times n_Z}$, $b_R\in\mathbb R^{m_R}$, $b^*\in\mathbb R^k$ and $b_Z\in\mathbb Z^{m_Z}$ be the blocks of the mixed integer program (25) of [Lig26]. For $x_R\in\mathbb R^{n_R}$ and $x_Z\in\mathbb Z^{n_Z}$ the following are equivalent:
--
--   1. $(x_R,x_Z)$ satisfies the equality constraints of (25):
--   $$X_Rx_R=b_R,\qquad Y_Rx_R+Y_Zx_Z=b^*,\qquad X_Zx_Z=b_Z;$$
--   2. there is an integral vector $y\in\mathbb Z^k$ with
--   $$-y+Y_Zx_Z=0,\qquad X_Zx_Z=b_Z,\qquad X_Rx_R=b_R,\qquad Y_Rx_R=b^*-y .$$
--
--   Thus the integer part of (25) fits the framework of Lemma 18 with linking matrix $C=-I$ and the integral right-hand side $[0;b_Z]$, even when $b^*$ is fractional. The continuous part becomes the LP (26) at the shifted right-hand side $b^*-y$, i.e. the global objective is $y\mapsto g'(b^*-y)$, which is convex whenever $g'$ is.
--
--   **Formalization Note** $Y_Zx_Z$ over $\mathbb R$ is written with the entrywise cast `YZ.map Int.cast`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 38, proof of Theorem 21: '[A_R, A_Z, b] = [X_R 0 b_R; Y_R Y_Z b*; 0 X_Z b_Z] for … b_R ∈ R^{m_R}, b* ∈ R^k, and b_Z ∈ Z^{m_Z}. We create k variables y ∈ Z^k that represent the contribution Y_R x_R of the fractional variables to the shared constraints … we will apply Lemma 18 to the constraint matrices C = I, A = [Y_Z; X_Z] … right-hand side vector b = [b*; b_Z]'. Since b* may be fractional, this statement uses y = Y_Z x_Z (C = −I, right-hand side [0; b_Z]) instead, see IDPDilation.theorem_21_integrality_gap.

import Mathlib

namespace IDPDilation

theorem theorem_21_shifted_reformulation {mR mZ k nR nZ : ℕ}
    (XR : Matrix (Fin mR) (Fin nR) ℝ) (YR : Matrix (Fin k) (Fin nR) ℝ)
    (YZ : Matrix (Fin k) (Fin nZ) ℤ) (XZ : Matrix (Fin mZ) (Fin nZ) ℤ)
    (bR : Fin mR → ℝ) (bstar : Fin k → ℝ) (bZ : Fin mZ → ℤ)
    (xR : Fin nR → ℝ) (xZ : Fin nZ → ℤ) :
    (XR.mulVec xR = bR ∧
        YR.mulVec xR + (YZ.map (Int.cast : ℤ → ℝ)).mulVec (fun j => (xZ j : ℝ)) = bstar ∧
        XZ.mulVec xZ = bZ) ↔
      ∃ y : Fin k → ℤ, -y + YZ.mulVec xZ = 0 ∧ XZ.mulVec xZ = bZ ∧
        XR.mulVec xR = bR ∧ YR.mulVec xR = bstar - fun i => (y i : ℝ) := by sorry

end IDPDilation
