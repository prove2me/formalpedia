-- Prove2me | Theorems.hex_b1.hex_e9.Thm_ScreeningTollsDamages_Gen_undamaged_le
-- name    : ScreeningTollsDamages.Gen.undamaged_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:47.838119+00:00
-- url     : https://prove2.me/theorems/b1e9d67c-b519-5c24-af90-2436f9381ed5
-- title:
--   Undamaged mechanisms are dominated by market-clearing tolls
-- statement:
--   Let $g$ be a continuous density on $[0,L]^2$, non-negative there and strictly positive on $(0,L)^2$, with associated measure $G$; let $s_A,s_B>0$ and let $(c_A^*,c_B^*)$ be market-clearing tolls. If $M$ is a feasible mechanism that does not use damages (every participating type receives quality $1$), then every type $(a,b)\in[0,L]^2$ is weakly worse off under $M$ than under the market-clearing toll mechanism:
--   $$u^M_{(a,b)}(a,b)\le \max\{(a-c_A^*)_+,\,(b-c_B^*)_+\}.$$
--
--   This is the welfare half of Lemma 1: without damages each good is sold at a single toll, and supply feasibility forces these tolls to be at least the market-clearing ones.
--
--   **Formalization Note** Stated on a general square $[0,L]^2$ (the baseline model has $L=1$; Section 7 uses $L = 1/\underline r$) so that it serves Theorem 1 and Corollaries 2 and 3 at once.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Lemma 1 (p. 16) and its proof in Appendix C.3 (p. 39)

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory

namespace ScreeningTollsDamages
namespace Gen

open Mechanism

theorem undamaged_le {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    (hgpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 < g p.1 p.2)
    (sA sB cA cB : ℝ) (hsA : 0 < sA) (hsB : 0 < sB)
    (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (M : Mechanism) (hM : M.Feasible (typeSquare L) (densityMeasure L g) sA sB)
    (hND : NoDamage (typeSquare L) M) :
    ∀ q ∈ typeSquare L, M.util q q ≤ max (max (q.1 - cA) 0) (max (q.2 - cB) 0) := by sorry

end Gen
end ScreeningTollsDamages
