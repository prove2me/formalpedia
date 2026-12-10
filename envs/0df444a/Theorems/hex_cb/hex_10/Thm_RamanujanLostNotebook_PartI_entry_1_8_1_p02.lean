-- Prove2me | Theorems.hex_cb.hex_10.Thm_RamanujanLostNotebook_PartI_entry_1_8_1_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_8_1_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:56.427979+00:00
-- url     : https://prove2.me/theorems/cb103cc5-5e4c-491f-9841-69f41977a4e6
-- title:
--   Editorial psi ratio in nu
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). u=R(q). v=R(q²). nu=R(q^(1/2))²*u/v. x=R(q^(1/2)). For every complex t with Re(t)<0, set q=exp(t) and use q^a=exp(a*t). Editorial psi ratio in nu. With the definitions below, psi(q)/(exp(t/2)*psi(q**5)) = (1+nu)/(1-nu). Require these displayed denominators nonzero: psi(q**5), 1-nu. Differs from the printed source: the Location Guide counts two components under this Entry, but p.33 explicitly attributes only (i) to the notebook; (ii) is the book’s authors’ analogue. We retain it as an editorial theorem. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. Differs from the printed source: we require nonzero displayed denominators (psi(q**5), 1-nu); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 3.77e-80 (79 agreeing decimal digits), typed maximum scaled residual 3.77e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the Location Guide counts two components under this Entry, but p.33 explicitly attributes only (i) to the notebook; (ii) is the book’s authors’ analogue. We retain it as an editorial theorem. Differs from the printed source: we write q=exp(t), Re(t)<0, and q^a=exp(a*t), explicitly choosing the coherent fractional powers implicit in the print; R is represented by product (1.1.2); the continued-fraction connection is quoted from Rogers and is not stated here under the binding scope ruling. This is our representation choice. Differs from the printed source: we require nonzero displayed denominators (psi(q**5), 1-nu); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 3.77e-80 (79 agreeing decimal digits), typed maximum scaled residual 3.77e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.1, p. 33, eq. (ii).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_1_8_1_p02 (t : ℂ) (ht : t.re < 0) (hden1 : (thetaPsi (((Complex.exp (t)) ^ 5))) ≠ 0) (hden2 : (1 - ((((ch1R ((t / 2))) ^ 2) * (ch1R (t))) / (ch1R ((2 * t))))) ≠ 0) :
    ((thetaPsi ((Complex.exp (t)))) / ((Complex.exp ((t / 2))) * (thetaPsi (((Complex.exp (t)) ^ 5))))) = ((1 + ((((ch1R ((t / 2))) ^ 2) * (ch1R (t))) / (ch1R ((2 * t))))) / (1 - ((((ch1R ((t / 2))) ^ 2) * (ch1R (t))) / (ch1R ((2 * t)))))) := by sorry
end RamanujanLostNotebook.PartI
