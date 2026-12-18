-- Prove2me | Theorems.hex_aa.hex_9e.Thm_ProperEqExtensive_L55_max_gate_lcp
-- name    : ProperEqExtensive.L55.max_gate_lcp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:11.384647+00:00
-- url     : https://prove2.me/theorems/aa9e32a1-4ad3-5223-bc49-ec07d8abd4f6
-- title:
--   Complementarity encoding of a max gate
-- statement:
--   For real numbers $a,b,c$,
--
--   $$a=\max\{b,c\}\iff a\ge b,\quad a\ge c,\quad (a-b)(a-c)=0 .$$
--
--   This is the complementarity encoding of a max gate used in the proof of Lemma 5.5. Together with the linear $+$, $-$ and $\times$-by-constant gates, it turns the fixed-point condition of a piecewise-linear arithmetic circuit into a linear complementarity problem whose data are affine in $\varepsilon$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.5, p. 14 (PDF p. 16): 'A max gate a = max{b, c} is equivalent to the constraint system a ≥ b, a ≥ c, (a − b)·(a − c) = 0.'

import Mathlib

namespace ProperEqExtensive.L55

theorem max_gate_lcp (a b c : ℝ) : a = max b c ↔ (b ≤ a ∧ c ≤ a ∧ (a - b) * (a - c) = 0) := by sorry

end ProperEqExtensive.L55
