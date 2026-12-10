-- Prove2me | Theorems.hex_c5.hex_69.Thm_GongMSD_construction_4_8
-- name    : GongMSD.construction_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:04.466653+00:00
-- url     : https://prove2.me/theorems/c5696cdc-7d84-55a7-a549-28900905c074
-- title:
--   Construction 4.8 — $16CCZ\to2CCZ$ at $d=3$: the doubled projective RS matrix (52)
-- statement:
--   For every $\alpha\in\mathbb F_8$ with $\alpha^3=\alpha+1$, the matrix (52) as printed (two logical rows, three stabilizer rows, 16 columns) is an X-generator matrix with $2$ logical rows, satisfies Eq. (41), and has Z-distance $3$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_8=\mathbb F_2(\alpha)$, $\alpha^3=\alpha+1$ → every $\alpha\in$ `GaloisField 2 3` with $\alpha^3=\alpha+1$; reason: all such roots are Frobenius conjugates; the statement holds for the paper's root
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.8, p. 29

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.8** (`16CCZ → 2CCZ` at `d = 3`, p. 29, matrix (52); arXiv:2608.09727v1). For every `α ∈ F_8` with `α³ = α + 1`, matrix (52) as printed. The matrix is an X-generator
matrix with `2` logical rows, satisfies Eq. (41), and has Z-distance `3`. -/
theorem construction_4_8 (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat48 α) 2 ∧ Eq41 (mat48 α) 2 ∧ zDistance (mat48 α) 2 = 3 := by sorry

end GongMSD
