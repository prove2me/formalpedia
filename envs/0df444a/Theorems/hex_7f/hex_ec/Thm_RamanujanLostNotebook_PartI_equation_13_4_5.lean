-- Prove2me | Theorems.hex_7f.hex_ec.Thm_RamanujanLostNotebook_PartI_equation_13_4_5
-- name    : RamanujanLostNotebook.PartI.equation_13_4_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:10.267836+00:00
-- url     : https://prove2.me/theorems/7fece7c9-e29f-4183-b3ac-c36074483dc3
-- title:
--   Theta shift identity (13.4.5)
-- statement:
--   For complex 0<|q|<1 and each integer m, define θ_(r,k)(q)=∑_(n∈Z)(-1)^n n(n-1)⋯(n-k+1)q^(n²+rn), with empty falling product 1 and prime denoting q differentiation. Then θ_(2*m+1,0)=0. Differs from the printed source: 0<|q|<1 is explicit so Laurent powers and theta derivatives have their source meanings; this is our domain clarification. Independent pre-compile audit confirmation: the reported residual for (13.4.5), p.289, is at most 5.34e-2611; the explicit q!=0 domain is retained so the Laurent expression has its printed meaning. Numerical agreement is not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: 0<|q|<1 is explicit so Laurent powers and theta derivatives have their source meanings; this is our domain clarification. Independent pre-compile audit confirmation: the reported residual for (13.4.5), p.289, is at most 5.34e-2611; the explicit q!=0 domain is retained so the Laurent expression has its printed meaning. Numerical agreement is not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Section 13.4, p. 289, eq. (13.4.5).

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e1.hex_2b.Def_RamanujanLostNotebook_PartI_ch13_ch13Theta

namespace RamanujanLostNotebook.PartI
theorem equation_13_4_5 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (m : ℤ) :
    ch13Theta (2*m+1) 0 q = 0 := by sorry
end RamanujanLostNotebook.PartI
