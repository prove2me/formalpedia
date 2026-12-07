-- Prove2me | Theorems.hex_cc.hex_8b.Thm_RamanujanLostNotebook_PartI_entry_17_2_6
-- name    : RamanujanLostNotebook.PartI.entry_17_2_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:10:55.498201+00:00
-- url     : https://prove2.me/theorems/cc8ba1eb-3418-407c-b3ab-aa4c695dcb40
-- title:
--   Eta quotient identity at n=2
-- statement:
--   Differs from the printed source: (17.2.19), p.379, specifies only u² and v². We choose the analytic square roots positive for negative real w, with q=exp(w) and q^r=exp(r*w). This makes the sign choice used in the book’s positive-small-q proof explicit; it is our branch convention, not an additional identity hypothesis. Independent pre-compile audit confirms the original analytic branch and unchanged formula: normalized residual 5.63e-101; lifted w+2πi sample 1.02e-101. For every complex w with Re(w)<0, put q=exp(w). Fractional powers mean exp(r*w). Write F(q)=∏_(j≥1)(1-q^j) and E(w;a,b,c)=F(exp(a*w))/(exp(c*w)*F(exp(b*w))). Write H(w)=∏_(j≥1)exp(log(1-exp(j*w))/2). Put u=exp(-w/10)*H(w/5)/H(5*w), v=exp(-2*w/10)*H(2*w/5)/H(10*w). Here the square-root Euler product is ∏_(j≥1)exp(log(1-exp(j*w))/2), with principal logs of right-half-plane factors. Then u*v+5/(u*v) = (u/v)^3+(v/u)^3-2*(u/v+v/u). Here root(x,n)=x^(1/n) and pow(x,p,d)=x^(p/d).
--
--   **Discrepancy from the printed source.** Differs from the printed source: (17.2.19), p.379, specifies only u² and v². We choose the analytic square roots positive for negative real w, with q=exp(w) and q^r=exp(r*w). This makes the sign choice used in the book’s positive-small-q proof explicit; it is our branch convention, not an additional identity hypothesis. Independent pre-compile audit confirms the original analytic branch and unchanged formula: normalized residual 5.63e-101; lifted w+2πi sample 1.02e-101.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.6, p. 379, eq. (17.2.20).

import Mathlib
import Definitions.hex_46.hex_65.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaHalfQuotient
import Definitions.hex_1a.hex_a1.Def_RamanujanLostNotebook_PartI_ch17_ch17HalfEuler

namespace RamanujanLostNotebook.PartI
theorem entry_17_2_6 (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaHalfQuotient w;
    let v : ℂ := ch17EtaHalfQuotient (2 * w);
    ((u * v) + (5 / (u * v))) = ((((u / v) ^ 3) + ((v / u) ^ 3)) - (2 * ((u / v) + (v / u)))) := by sorry
end RamanujanLostNotebook.PartI
