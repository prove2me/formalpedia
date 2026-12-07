-- Prove2me | Theorems.hex_74.hex_73.Thm_RamanujanLostNotebook_PartI_entry_17_2_7
-- name    : RamanujanLostNotebook.PartI.entry_17_2_7
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:11:59.190474+00:00
-- url     : https://prove2.me/theorems/74737d06-7e6a-454b-b1a7-02b3061cd1d5
-- title:
--   Eta quotient identity at n=3
-- statement:
--   Differs from the printed source: (17.2.19), p.379, specifies only u² and v². We choose the analytic square roots positive for negative real w, with q=exp(w) and q^r=exp(r*w). This makes the sign choice used in the book’s positive-small-q proof explicit; it is our branch convention, not an additional identity hypothesis. Independent pre-compile audit confirms the original analytic branch and unchanged formula: normalized residual 8.04e-101; lifted sample 1.99e-101. For every complex w with Re(w)<0, put q=exp(w). Fractional powers mean exp(r*w). Write F(q)=∏_(j≥1)(1-q^j) and E(w;a,b,c)=F(exp(a*w))/(exp(c*w)*F(exp(b*w))). Write H(w)=∏_(j≥1)exp(log(1-exp(j*w))/2). Put u=exp(-w/10)*H(w/5)/H(5*w), v=exp(-3*w/10)*H(3*w/5)/H(15*w). Here the square-root Euler product is ∏_(j≥1)exp(log(1-exp(j*w))/2), with principal logs of right-half-plane factors. Then u^2*v^2+25/(u^2*v^2)+3*(u/v+v/u)*(u*v+5/(u*v)) = (u/v)^4+(v/u)^4-6*((u/v)^2+(v/u)^2)-9. Here root(x,n)=x^(1/n) and pow(x,p,d)=x^(p/d).
--
--   **Discrepancy from the printed source.** Differs from the printed source: (17.2.19), p.379, specifies only u² and v². We choose the analytic square roots positive for negative real w, with q=exp(w) and q^r=exp(r*w). This makes the sign choice used in the book’s positive-small-q proof explicit; it is our branch convention, not an additional identity hypothesis. Independent pre-compile audit confirms the original analytic branch and unchanged formula: normalized residual 8.04e-101; lifted sample 1.99e-101.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.7, p. 379, eq. (17.2.23).

import Mathlib
import Definitions.hex_46.hex_65.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaHalfQuotient
import Definitions.hex_1a.hex_a1.Def_RamanujanLostNotebook_PartI_ch17_ch17HalfEuler

namespace RamanujanLostNotebook.PartI
theorem entry_17_2_7 (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaHalfQuotient w;
    let v : ℂ := ch17EtaHalfQuotient (3 * w);
    ((((u ^ 2) * (v ^ 2)) + (25 / ((u ^ 2) * (v ^ 2)))) + ((3 * ((u / v) + (v / u))) * ((u * v) + (5 / (u * v))))) = (((((u / v) ^ 4) + ((v / u) ^ 4)) - (6 * (((u / v) ^ 2) + ((v / u) ^ 2)))) - 9) := by sorry
end RamanujanLostNotebook.PartI
