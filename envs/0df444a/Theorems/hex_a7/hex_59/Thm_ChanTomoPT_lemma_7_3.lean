-- Prove2me | Theorems.hex_a7.hex_59.Thm_ChanTomoPT_lemma_7_3
-- name    : ChanTomoPT.lemma_7_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:36.148785+00:00
-- url     : https://prove2.me/theorems/a7592b42-f0da-5651-9281-2ccd0f0e3558
-- title:
--   Lemma 7.3 — (1/d1)‖tr_{H3}(|V⟩⟩(⟨⟨U_xW| − ⟨⟨U_yW|))‖₁ is √(2/d1)-Lipschitz
-- statement:
--   Let $U_x,U_y\in\mathbb U_{d_2d_3}$ act on $H_2\otimes H_3$ and $V,W:H_1\to H_2\otimes H_3$ be sub-isometries. Then $f(U_x,U_y)=\frac1{d_1}\|\operatorname{tr}_{H_3}(|V\rangle\!\rangle(\langle\!\langle U_xW|-\langle\!\langle U_yW|))\|_1$ satisfies $|f(U_x,U_y)-f(U_x',U_y')|\le\sqrt{2/d_1}\sqrt{\|U_x-U_x'\|_F^2+\|U_y-U_y'\|_F^2}$.
--
--   Differences from the source:
--   - encoding: H_2 ⊗ H_3, sub-isometry → index type Fin d2 × Fin d3; I − V†V positive semidefinite; reason: Lean encoding
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 7.3, p. 66

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_8c.hex_4f.Def_ChanTomoPT_matrixNorms

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 7.3** (arXiv:2604.17369v2, Lemma 7.3, pp. 66–67). Let `H_1, H_2, H_3` have dimensions
`d1, d2, d3`, `U_x, U_y ∈ U_{d2 d3}` unitaries on `H_2 ⊗ H_3`, and `V, W : H_1 → H_2 ⊗ H_3`
sub-isometries (`V†V, W†W ≤ I_{H_1}`). Then
`f(U_x, U_y) = (1/d1) ‖tr_{H_3}(|V⟩⟩(⟨⟨U_x W| − ⟨⟨U_y W|))‖₁` is `√(2/d1)`-Lipschitz:
`|f(U_x, U_y) − f(U′_x, U′_y)| ≤ √(2/d1) √(‖U_x − U′_x‖_F² + ‖U_y − U′_y‖_F²)`.

`H_2 ⊗ H_3` is indexed by `Fin d2 × Fin d3`; `trAncDiff` is `tr_{H_3}(|X⟩⟩(⟨⟨Y| − ⟨⟨Y′|))`. -/
theorem lemma_7_3 (d1 d2 d3 : ℕ) (V W : Matrix (Fin d2 × Fin d3) (Fin d1) ℂ)
    (hV : (1 - Vᴴ * V).PosSemidef) (hW : (1 - Wᴴ * W).PosSemidef)
    (Ux Uy Ux' Uy' : Matrix.unitaryGroup (Fin d2 × Fin d3) ℂ) :
    |WildeQIT.traceNorm (trAncDiff V ((Ux : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) * W)
        ((Uy : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) * W)) / d1 -
      WildeQIT.traceNorm (trAncDiff V ((Ux' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) * W)
        ((Uy' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) * W)) / d1| ≤
      Real.sqrt (2 / d1) * Real.sqrt (frobNorm ((Ux : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) -
          (Ux' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ)) ^ 2 +
        frobNorm ((Uy : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ) -
          (Uy' : Matrix (Fin d2 × Fin d3) (Fin d2 × Fin d3) ℂ)) ^ 2) := by sorry

end ChanTomoPT
