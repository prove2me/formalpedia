-- Prove2me | Theorems.hex_6b.hex_3c.Thm_RamanujanLostNotebook_PartI_equation_13_4_7
-- name    : RamanujanLostNotebook.PartI.equation_13_4_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:47:18.653409+00:00
-- url     : https://prove2.me/theorems/6b3c903a-2065-4eeb-8de3-782e097dd3e2
-- title:
--   Theta shift identity (13.4.7)
-- statement:
--   For complex 0<|q|<1 and each integer m, define θ_(r,k)(q)=∑_(n∈Z)(-1)^n n(n-1)⋯(n-k+1)q^(n²+rn), with empty falling product 1 and prime denoting q differentiation. Then θ_(2*m+1,1)=(-1)^m q^(-m²-m) θ_(1,1). Differs from the printed source: 0<|q|<1 is explicit so Laurent powers and theta derivatives have their source meanings; this is our domain clarification. Independent pre-compile audit confirmation: the reported residual for (13.4.7), p.290, is at most 1.15e-84; the explicit q!=0 domain is retained so the Laurent expression has its printed meaning. Numerical agreement is not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: 0<|q|<1 is explicit so Laurent powers and theta derivatives have their source meanings; this is our domain clarification. Independent pre-compile audit confirmation: the reported residual for (13.4.7), p.290, is at most 1.15e-84; the explicit q!=0 domain is retained so the Laurent expression has its printed meaning. Numerical agreement is not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 290, eq. (13.4.7).

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta

namespace RamanujanLostNotebook.PartI
theorem equation_13_4_7 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m+1) 1 q = (-1 : ℂ)^m * q^(-m*m-m) * ch13Theta 1 1 q := by sorry
end RamanujanLostNotebook.PartI
