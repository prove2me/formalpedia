-- Prove2me | Theorems.hex_51.hex_fb.Thm_GongMSD_construction_4_9
-- name    : GongMSD.construction_4_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:04.367182+00:00
-- url     : https://prove2.me/theorems/51fbe6d0-09bc-59dd-8d4d-9269bc8aaa90
-- title:
--   Construction 4.9 — $(6k+2)CCZ\to2kCCZ$ at $d=2$ for every $k\ge1$ (block matrix (53))
-- statement:
--   For every $\alpha\in\mathbb F_8$ with $\alpha^3=\alpha+1$ and every $k\ge1$, the block matrix (53) — block row $j$ is $(L,S,\dots,S,M,0,\dots,0)$ with $j-1$ copies of $S$, $L=\begin{pmatrix}0&1\\0&1\end{pmatrix}$, $M=\begin{pmatrix}\alpha^2&\alpha^4&\cdots&\alpha^{12}\\\alpha&\alpha^2&\cdots&\alpha^6\end{pmatrix}$, $S$ the $2\times6$ all-ones block, last row all ones — is an X-generator matrix with $2k$ logical rows, satisfies Eq. (41) and has Z-distance $2$.
--
--   Differences from the source:
--   - reading: distance $d$ of the protocol (title) → the Z-distance `zDistance` (Proposition 3.2: least weight of $v\perp\mathcal G_0$, $v\not\perp\mathcal G$); reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
--   - encoding: $\mathbb F_8=\mathbb F_2(\alpha)$, $\alpha^3=\alpha+1$ → every $\alpha\in$ `GaloisField 2 3` with $\alpha^3=\alpha+1$; reason: all such roots are Frobenius conjugates; the statement holds for the paper's root
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Construction 4.9, p. 29

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Construction 4.9** (`(6k+2)CCZ → 2kCCZ` at `d = 2`; arXiv:2608.09727v1, p. 29). For every
`α ∈ F_8` with `α³ = α + 1` and every `k ≥ 1`, the block matrix (53) is an X-generator matrix with
`2k` logical rows, satisfies Eq. (41), and has Z-distance `2`. -/
theorem construction_4_9 (α : BinField 3) (hα : α ^ 3 = α + 1) (k : ℕ) (hk : 1 ≤ k) :
    IsXGenerator (mat49 α k) (2 * k) ∧ Eq41 (mat49 α k) (2 * k) ∧ zDistance (mat49 α k) (2 * k) = 2 := by sorry

end GongMSD
