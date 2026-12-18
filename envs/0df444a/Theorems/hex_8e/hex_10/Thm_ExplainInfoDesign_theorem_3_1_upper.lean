-- Prove2me | Theorems.hex_8e.hex_10.Thm_ExplainInfoDesign_theorem_3_1_upper
-- name    : ExplainInfoDesign.theorem_3_1_upper
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:26.03572+00:00
-- url     : https://prove2.me/theorems/8e101ae5-c5d8-5646-ad04-17ff6f0178fa
-- title:
--   Tightness of the $1/2$ single-dimensional PoE
-- statement:
--   For every $\varepsilon>0$ there is one instance $\mathcal I=(F,u)$, with $F$ a continuous prior on $[0,1]$ (absolutely continuous with full support) and $u:[0,1]\to[0,1]$ upper semicontinuous, such that for every $K\ge2$
--   $$\mathrm{OPT}_{\mathcal I}(K)>0\quad\text{and}\quad\mathrm{OPT}^{\mathrm{part}}_{\mathcal I}(K)\le\Big(\frac12+\varepsilon\Big)\mathrm{OPT}_{\mathcal I}(K).$$
-- source:
--   Chen, Lin, Tang, Tucker-Foltz, Explainable Information Design, arXiv:2508.14196v4, https://arxiv.org/abs/2508.14196v4, Theorem 3.1, upper-bound part (p. 11)

import Mathlib
import Definitions.hex_22.hex_66.Def_ExplainInfoDesign_IntervalPartitional
open MeasureTheory Set

namespace ExplainInfoDesign

theorem theorem_3_1_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Measure ℝ) (u : ℝ → ℝ), IsContinuousPrior stateInterval F ∧
      IsUtility stateInterval u ∧ ∀ K : ℕ, 2 ≤ K →
        0 < OPT F u K ∧ OPTpart F u K ≤ (1 / 2 + ε) * OPT F u K := by sorry

end ExplainInfoDesign
