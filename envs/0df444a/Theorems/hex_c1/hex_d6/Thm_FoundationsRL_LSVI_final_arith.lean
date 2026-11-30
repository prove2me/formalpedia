-- Prove2me | Theorems.hex_c1.hex_d6.Thm_FoundationsRL_LSVI_final_arith
-- name    : FoundationsRL.LSVI.final_arith
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:08.26267+00:00
-- url     : https://prove2.me/theorems/c1d62337-1d40-4e25-9767-cf8cd5aae316
-- title:
--   Arithmetic for the rate $H\sqrt{d^3TL\log(1+T/d)}$
-- statement:
--   Final arithmetic of Proposition 46.
--
--   For integers $d\ge1$, $HT\ge2$, reals $\delta\in(0,1)$, $c\ge0$, and $L=\log(HT/\delta)$,
--   $$H(1+2\sqrt{c\,d^2L})\sqrt{2dT\log(1+T/d)}+\sqrt{2TH\log(2/\delta)}\le(4+4\sqrt c)\,H\sqrt{d^3TL\log(1+T/d)}.$$
-- source:
--   Foster & Rakhlin, Foundations of Reinforcement Learning and Interactive Decision Making, arXiv:2312.16730v1, §7.2.2, pp. 134–137

import Mathlib

open MeasureTheory ProbabilityTheory

namespace FoundationsRL.LSVI

universe u v w

theorem final_arith (d H T : ℕ) (hd : 1 ≤ d) (hHT : 2 ≤ H * T) (δ c : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hc : 0 ≤ c) :
    (H : ℝ) * ((1 + 2 * Real.sqrt (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ))) *
        Real.sqrt (2 * d * T * Real.log (1 + (T : ℝ) / d))) +
      Real.sqrt (2 * T * H * Real.log (2 / δ)) ≤
    (4 + 4 * Real.sqrt c) * H * Real.sqrt ((d : ℝ) ^ 3 * T * Real.log ((H : ℝ) * T / δ) *
      Real.log (1 + (T : ℝ) / d)) := by
  sorry

end FoundationsRL.LSVI
