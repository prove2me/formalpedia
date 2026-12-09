-- Prove2me | Theorems.hex_c8.hex_64.Thm_GongMSD_cs_overhead_optimality_A4
-- name    : GongMSD.cs_overhead_optimality_A4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:47.756035+00:00
-- url     : https://prove2.me/theorems/c8649a1d-1341-5fd1-8a12-cd539e216251
-- title:
--   App. A.4 — an $\mathbb F_4$ CS-to-CS protocol with $d\ge2$ has $n\ge2k$, and $n\ge2k+2$ with a full-support stabilizer
-- statement:
--   Let $G$ be an X-generator matrix over $\mathbb F_4$ with $n$ columns and $k$ logical rows that satisfies Eq. (67) and has Z-distance at least $2$. Then $n\ge2k$; if moreover some X stabilizer (a vector of $\mathcal G_0$) has all $n$ coordinates nonzero, then $n\ge2k+2$.
--
--   Differences from the source:
--   - reading: $d\ge2$ → Z-distance $\ge2$; reason: p. 3 defines the distance as the number of faulty inputs needed for an undetected logical failure; X errors are twirled away (Prop. 3.3)
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Optimality of asymptotic overhead two (App. A.4, PDF 62), p. 62

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Optimality of asymptotic overhead two** (arXiv:2608.09727v1, App. A.4, p. 62). An `F_4`
X-generator matrix with `k` logical rows satisfying Eq. (67) and Z-distance `≥ 2` has `n ≥ 2k`; if
some X stabilizer has full support (weight `n`), then `n ≥ 2k + 2`. -/
theorem cs_overhead_optimality_A4 {m n : ℕ} (G : Fin m → Fin n → BinField 2) (k : ℕ)
    (hG : IsXGenerator G k) (h67 : ThreeOrth G k) (hd : 2 ≤ zDistance G k) :
    2 * k ≤ n ∧ ((∃ v ∈ stabSpace G k, ∀ i, v i ≠ 0) → 2 * k + 2 ≤ n) := by sorry

end GongMSD
