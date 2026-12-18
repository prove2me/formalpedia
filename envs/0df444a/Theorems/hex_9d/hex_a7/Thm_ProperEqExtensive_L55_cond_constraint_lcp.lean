-- Prove2me | Theorems.hex_9d.hex_a7.Thm_ProperEqExtensive_L55_cond_constraint_lcp
-- name    : ProperEqExtensive.L55.cond_constraint_lcp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:39:11.706661+00:00
-- url     : https://prove2.me/theorems/9da71fab-e5cd-5e51-b8f3-ca1082d202cf
-- title:
--   Complementarity encoding of the conditional proper-response constraint
-- statement:
--   Let $x,y,\varepsilon,\Delta$ be real numbers and write $[t]^+=\max\{t,0\}$. Then
--
--   $$[x-\varepsilon y]^+\cdot[\Delta]^+=0\iff\bigl(\Delta>0\implies x\le\varepsilon y\bigr).$$
--
--   In the proof of Lemma 5.5 this is applied with $x=x_i[\sigma]$, $y=x_i[\sigma']$ and $\Delta=u_i^*[\sigma']-u_i^*[\sigma]$. The complementarity constraint $[x_i[\sigma]-\varepsilon x_i[\sigma']]^+\cdot[u^*_i[\sigma']-u^*_i[\sigma]]^+=0$ then encodes exactly the conditional constraint of LP (4): if $u^*_i(\sigma)<u^*_i(\sigma')$, then $x_i[\sigma]\le\varepsilon\,x_i[\sigma']$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.5, p. 14 (PDF p. 16): constraint [x_i[σ] − ε·x_i[σ′]]⁺·[u*_i[σ′,∅] − u*_i[σ,∅]]⁺ = 0 and the sentence following it.

import Mathlib

namespace ProperEqExtensive.L55

theorem cond_constraint_lcp (x y ε du : ℝ) : max (x - ε * y) 0 * max du 0 = 0 ↔ (0 < du → x ≤ ε * y) := by sorry

end ProperEqExtensive.L55
