-- Prove2me | Theorems.hex_b4.hex_04.Thm_TestingEstimation_Dense_Main_label_card_log
-- name    : TestingEstimation.Dense.Main.label_card_log
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:52:28.874789+00:00
-- url     : https://prove2.me/theorems/b4045884-c62f-40f6-a6f5-99499cfc96f7
-- title:
--   Logarithmic size of the label alphabet
-- statement:
--   Let $a\ge0$, $s=a+2$, $\gamma>0$ and $L=\lceil\gamma^{-2}\rceil$. The label set $\Lambda=(\mathcal C\times\Omega)^L$, where $\mathcal C$ is the set of symbols (empty, signed cost, or signed derivative with an anchor graph on $a$ vertices) and $\Omega$ the set of colors (bottom or a pair of adjacency vectors to the $a$ anchors), satisfies
--
--   $$\log_2|\Lambda|\le(\gamma^{-2}+1)\cdot3s^2.$$
--
--   This is the bound $\log|\Lambda|=O(s^2\gamma^{-2})$ of §4.2 and equation (7), which makes the alphabet dependence of the sampling theorem polynomial.
-- source:
--   Paper: Carenini, Kushnir, Seth, Shapira, Testing Implies Distance Estimation with Polynomial Loss (STOC 2027 submission #583), proof of Theorem 2, pp. 16-17 (The algorithm; Correctness for n > N_0; Query complexity).

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace TestingEstimation.Dense.Main

theorem label_card_log (a : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    logTwo (Fintype.card (Label a γ) : ℝ) ≤ ((γ^2)⁻¹ + 1) * (3 * ((a+2 : ℕ) : ℝ)^2) := by sorry

end TestingEstimation.Dense.Main
