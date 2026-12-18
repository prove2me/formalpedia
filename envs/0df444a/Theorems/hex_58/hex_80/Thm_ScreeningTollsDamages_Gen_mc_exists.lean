-- Prove2me | Theorems.hex_58.hex_80.Thm_ScreeningTollsDamages_Gen_mc_exists
-- name    : ScreeningTollsDamages.Gen.mc_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:49.289484+00:00
-- url     : https://prove2.me/theorems/5880e4e0-32c7-526a-ac46-dc49b6bfec81
-- title:
--   Market-clearing tolls exist
-- statement:
--   Let $g$ be a continuous density on $[0,L]^2$ ($L>0$) that is non-negative there and strictly positive on the open square $(0,L)^2$, and let $G$ be the measure with density $g$ on $[0,L]^2$. If $s_A,s_B>0$ and $s_A+s_B\le G([0,L]^2)$, then there are market-clearing tolls: non-negative $c_A^*,c_B^*$ such that the toll mechanism $\{(A,1,c_A^*),(B,1,c_B^*)\}$ allocates exactly $s_A$ units of $A$ and $s_B$ units of $B$.
--
--   Theorem 1 (p. 14) asserts the existence of these tolls ("These tolls are chosen so that the whole supply of both goods is allocated").
--
--   **Formalization Note** Stated on a general square $[0,L]^2$ (the baseline model has $L=1$; Section 7 uses $L = 1/\underline r$) so that it serves Theorem 1 and Corollaries 2 and 3 at once.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Theorem 1 (p. 14)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory

namespace ScreeningTollsDamages
namespace Gen

open Mechanism

theorem mc_exists {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (sA sB : ℝ) (hsA : 0 < sA) (hsB : 0 < sB)
    (hs : sA + sB ≤ ∫ p in typeSquare L, g p.1 p.2) :
    ∃ cA cB : ℝ, IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB := by sorry

end Gen
end ScreeningTollsDamages
