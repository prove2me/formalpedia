-- Prove2me | Theorems.hex_83.hex_ca.Thm_ParetoTiers_equal_thirds_contraction
-- name    : ParetoTiers.equal_thirds_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:03:59.576414+00:00
-- url     : https://prove2.me/theorems/83ca3d0c-cdff-555c-962f-6bc93eab2fb1
-- title:
--   The equal-mass three-tier contraction
-- statement:
--   Let a quality law on the unit interval have mean $m$ below or equal to a benchmark $q$ in the unit interval. Write $u=E[(Q-q)_+]$ and suppose $u>2(q-m)$. Then the equally weighted distribution on $$m-u,\quad q,\quad 2m+u-q$$ has three distinct tiers and is a mean-preserving contraction of the given law. This is the feasibility step in the construction of a strict improvement.
-- source:
--   Kang and Dworczak, https://arxiv.org/pdf/2609.22652v1, proof of Theorem 2, pp. 16–17, definition of F^(3) and the two stop-loss inequalities.

import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms
open MeasureTheory Set ParetoTiers

theorem ParetoTiers.equal_thirds_contraction (F : Measure ℝ) (hF : IsDist01 F) (q : ℝ)
    (hq : q ∈ Icc (0 : ℝ) 1) (hm : mean F ≤ q)
    (hu : 2 * (q - mean F) < upside F q) :
    let L := mean F - upside F q
    let H := 2 * mean F + upside F q - q
    let w := ENNReal.ofReal (1 / 3)
    let D := w • Measure.dirac L + w • Measure.dirac q + w • Measure.dirac H
    IsMPC D F ∧ numTiers D = 3 := by sorry
