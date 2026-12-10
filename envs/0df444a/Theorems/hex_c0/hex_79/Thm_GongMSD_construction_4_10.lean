-- Prove2me | Theorems.hex_c0.hex_79.Thm_GongMSD_construction_4_10
-- name    : GongMSD.construction_4_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:43.067354+00:00
-- url     : https://prove2.me/theorems/c079de9b-a2bd-59cd-9144-31b21e332c88
-- title:
--   Construction 4.10 — $21CCZ\to3CCZ$ at $d=3$ on three projective lines (54)
-- statement:
--   For every $\alpha\in\mathbb F_8$ with $\alpha^3=\alpha+1$, the matrix (54): rows $\mathrm{ev}(YZ^2),\mathrm{ev}(ZX^2),\mathrm{ev}(XY^2)$ (logical), $\mathrm{ev}(X),\mathrm{ev}(Y),\mathrm{ev}(Z)$ on the 21 points $(0:1:\gamma),(\gamma:0:1),(1:\gamma:0)$, $\gamma\in\mathbb F_8^\times$ is an X-generator matrix with $3$ logical rows, satisfies Eq. (41), and has Z-distance $3$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_8=\mathbb F_2(\alpha)$, $\alpha^3=\alpha+1$ → every $\alpha\in$ `GaloisField 2 3` with $\alpha^3=\alpha+1$; reason: all such roots are Frobenius conjugates; the statement holds for the paper's root
--   - reading: "The distance of this code is three" (footnote a: the text verifies $\ge3$) → Z-distance exactly $3$; reason: the title states $d=3$
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.10, p. 29

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.10** (`21CCZ → 3CCZ` at `d = 3`, p. 29, matrix (54); arXiv:2608.09727v1). For every `α ∈ F_8` with `α³ = α + 1`, matrix (54) on the 21 points `(0:1:γ), (γ:0:1), (1:γ:0)`. The matrix is an X-generator
matrix with `3` logical rows, satisfies Eq. (41), and has Z-distance `3`. -/
theorem construction_4_10 (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat410 α) 3 ∧ Eq41 (mat410 α) 3 ∧ zDistance (mat410 α) 3 = 3 := by sorry

end GongMSD
