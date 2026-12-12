-- Prove2me | Theorems.hex_c8.hex_f9.Thm_RamanujanLostNotebook_PartI_theorem_13_5_1_unique
-- name    : RamanujanLostNotebook.PartI.theorem_13_5_1_unique
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:47:10.93108+00:00
-- url     : https://prove2.me/theorems/c8f9d4e5-d193-4495-9d3a-f9f07622c339
-- title:
--   Existence and uniqueness of the recursive coefficients
-- statement:
--   For every |q|<1 the canonical y_i satisfy (13.5.1); any other family with y_0=0 satisfying all equations agrees with it. Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: the punctured recursion residuals are 2.65e-3676,8.43e-80,1.70e-86 at q=.3+.4i,-.6,.55i, and the combined-exponent continuation has zero residual at q=0. The p.291 recursion convention is retained; these checks do not prove uniqueness.
--
--   **Discrepancy from the printed source.** Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: the punctured recursion residuals are 2.65e-3676,8.43e-80,1.70e-86 at q=.3+.4i,-.6,.55i, and the combined-exponent continuation has zero residual at q=0. The p.291 recursion convention is retained; these checks do not prove uniqueness.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.5.1, p. 291, eq. (13.5.1).

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem theorem_13_5_1_unique (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ N : ℕ, ch13Rec q (ch13Y q) N = 0) ∧
    (∀ y : ℕ → ℂ, y 0 = 0 → (∀ N : ℕ, ch13Rec q y N = 0) → y = ch13Y q) := by sorry
end RamanujanLostNotebook.PartI
