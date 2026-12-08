-- Prove2me | Theorems.hex_ce.hex_bb.Thm_Helfgott_sum_arcs_le_integral_book
-- name    : Helfgott.sum_arcs_le_integral_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T10:03:57.87581+00:00
-- url     : https://prove2.me/theorems/cebb46e6-923f-5ddb-b571-d5d6712cf27a
-- title:
--   Sum of arc integrals bounded by the full-circle integral (book form)
-- statement:
--   离散性：当 δ₀Q² ≤ x/2 时，各弧是互不相交的（半径 < 半周长），故弧上的积分之和不超过整圆的积分：Σ_{q∈Qset Q}Σ_{b∈Bset q} ∫_{arc} g ≤ ∫_{AddCircle 1} g，对连续非负的 g。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/MinorArcs/LargeSieveArcs.lean, theorem sum_arcs_le_integral (line 315)

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem sum_arcs_le_integral_book (g : AddCircle (1 : ℝ) → ℝ) (hg : Continuous g) (hg0 : ∀ α, 0 ≤ g α)
    {δ₀ Q x : ℝ} (hx : 0 < x) (hδ₀ : 0 < δ₀) (hQ : 0 < Q) (hQx : δ₀ * Q ^ 2 ≤ x / 2) :
    ∑ q ∈ Qset Q, ∑ b ∈ Bset q, ∫ α in arc δ₀ Q x q b, g α ≤ ∫ α, g α := by
  sorry

end Helfgott
