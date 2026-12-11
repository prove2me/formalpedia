-- Prove2me | Theorems.hex_5b.hex_fb.Thm_RamanujanLostNotebook_PartI_theorem_1_8_1_p01
-- name    : RamanujanLostNotebook.PartI.theorem_1_8_1_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:58.098507+00:00
-- url     : https://prove2.me/theorems/5bfb9080-36b5-41ee-9000-d578ddc6e183
-- title:
--   Editorial mu product identity 1
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). u=R(q). w=R(q⁴). mu=u*w. For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Editorial mu product identity 1. With the definitions below, mu/(1-mu)**2*((1-3*mu+mu**2)/(1+2*mu+mu**2))**5 = q/chi(q)**24. Require these displayed denominators nonzero: 1-mu, 1+2*mu+mu**2. Differs from the printed source: the tau parameter with Im(tau)>0 is written as t=2*pi*i*tau with Re(t)<0; this is a bijective change of parameter. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. Differs from the printed source: we require nonzero displayed denominators (1-mu, 1+2*mu+mu**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 4.94e-83 (82 agreeing decimal digits), typed maximum scaled residual 4.94e-83 (82 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the tau parameter with Im(tau)>0 is written as t=2*pi*i*tau with Re(t)<0; this is a bijective change of parameter. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. Differs from the printed source: we require nonzero displayed denominators (1-mu, 1+2*mu+mu**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 4.94e-83 (82 agreeing decimal digits), typed maximum scaled residual 4.94e-83 (82 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Theorem 1.8.1, p. 39, row 1, first equality.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem theorem_1_8_1_p01 (t : ℂ) (ht : t.re < 0) (hden1 : (1 - ((ch1R (t)) * (ch1R ((4 * t))))) ≠ 0) (hden2 : ((1 + (2 * ((ch1R (t)) * (ch1R ((4 * t)))))) + (((ch1R (t)) * (ch1R ((4 * t)))) ^ 2)) ≠ 0) :
    ((((ch1R (t)) * (ch1R ((4 * t)))) / ((1 - ((ch1R (t)) * (ch1R ((4 * t))))) ^ 2)) * ((((1 - (3 * ((ch1R (t)) * (ch1R ((4 * t)))))) + (((ch1R (t)) * (ch1R ((4 * t)))) ^ 2)) / ((1 + (2 * ((ch1R (t)) * (ch1R ((4 * t)))))) + (((ch1R (t)) * (ch1R ((4 * t)))) ^ 2))) ^ 5)) = ((Complex.exp (t)) / ((thetaChi ((Complex.exp (t)))) ^ 24)) := by sorry
end RamanujanLostNotebook.PartI
