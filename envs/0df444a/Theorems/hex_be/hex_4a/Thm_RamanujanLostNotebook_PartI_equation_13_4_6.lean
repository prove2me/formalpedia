-- Prove2me | Theorems.hex_be.hex_4a.Thm_RamanujanLostNotebook_PartI_equation_13_4_6
-- name    : RamanujanLostNotebook.PartI.equation_13_4_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:18.284756+00:00
-- url     : https://prove2.me/theorems/be4a2610-e2bb-4a95-88d6-656ed527a79a
-- title:
--   Theta shift identity (13.4.6)
-- statement:
--   For complex 0<|q|<1 and each integer m, define θ_(r,k)(q)=∑_(n∈Z)(-1)^n n(n-1)⋯(n-k+1)q^(n²+rn), with empty falling product 1 and prime denoting q differentiation. Then θ_(2*m,1)=(-1)^(m-1) m q^(-m²) θ_(0,0). Differs from the printed source: 0<|q|<1 is explicit so Laurent powers and theta derivatives have their source meanings; this is our domain clarification. Independent pre-compile audit confirmation: the reported residual for (13.4.6), p.289, is at most 6.43e-86; the explicit q!=0 domain is retained so the Laurent expression has its printed meaning. Numerical agreement is not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: 0<|q|<1 is explicit so Laurent powers and theta derivatives have their source meanings; this is our domain clarification. Independent pre-compile audit confirmation: the reported residual for (13.4.6), p.289, is at most 6.43e-86; the explicit q!=0 domain is retained so the Laurent expression has its printed meaning. Numerical agreement is not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 289, eq. (13.4.6).

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta

namespace RamanujanLostNotebook.PartI
theorem equation_13_4_6 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m) 1 q = (-1 : ℂ)^(m-1) * q^(-m*m) * (m : ℂ) * ch13Theta 0 0 q := by sorry
end RamanujanLostNotebook.PartI
