-- Prove2me | Theorems.hex_8f.hex_5d.Thm_XYSort_projection_update_stability
-- name    : XYSort.projection_update_stability
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T21:10:15.963965+00:00
-- url     : https://prove2.me/theorems/8f5de535-3ef7-5afa-9823-8b3a8253cf66
-- title:
--   Stability of the diagonal update for an orthogonal projection
-- statement:
--   Let $P$ be a real orthogonal projection matrix and $D$ diagonal with entries in $[1/s,s]$ for $s\ge1$. For a square matrix $X$ of the same size define
--
--   $$A(X)=I-X+XD^2X,\qquad Q(X)=DXA(X)^{-1}XD.$$
--
--   Then $A(P)$ is invertible, $\|A(P)^{-1}\|\le s^2$, and $Q(P)$ is the orthogonal projection onto $D\,\mathrm{im}(P)$. For every real matrix $W$ with $\|W-P\|\le1/(8s^4)$, the matrix $A(W)$ is invertible and
--
--   $$\|A(W)^{-1}\|\le2s^2,\qquad \|Q(W)-Q(P)\|\le16s^8\|W-P\|.$$
--
--   All norms are Euclidean operator norms. This controls the loss of precision when the rows of the weighted least-squares problem are rescaled.
-- source:
--   Or Zamir, Sorting X + Y in O(n² log log n) Time, https://zamir.prof/pub/xysort.pdf, p. 20, Appendix A.3, “Changing the weights”, formulas for A(P) and Q(P) and the resulting perturbation bound. The inverse and difference estimates allow a nonsymmetric approximation W.

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
open Matrix
open scoped Matrix.Norms.L2Operator

theorem XYSort.projection_update_stability {ι : Type} [Fintype ι] [DecidableEq ι]
    (P W : Matrix ι ι ℝ) (d : ι → ℝ) (s : ℝ)
    (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (hd : ∀ i, 1/s ≤ d i ∧ d i ≤ s) (hw : ‖W-P‖ ≤ 1/(8*s^4)) :
    let D := diagonal d
    let A := fun X : Matrix ι ι ℝ => 1 - X + X * D^2 * X
    let Q := fun X : Matrix ι ι ℝ => D * X * (A X)⁻¹ * X * D
    IsUnit (A P) ∧ ‖(A P)⁻¹‖ ≤ s^2 ∧
      (Q P)ᵀ = Q P ∧ Q P * Q P = Q P ∧ Set.range (Q P).mulVec = D.mulVec '' Set.range P.mulVec ∧
      IsUnit (A W) ∧ ‖(A W)⁻¹‖ ≤ 2*s^2 ∧ ‖Q W - Q P‖ ≤ 16*s^8*‖W-P‖ := by sorry
