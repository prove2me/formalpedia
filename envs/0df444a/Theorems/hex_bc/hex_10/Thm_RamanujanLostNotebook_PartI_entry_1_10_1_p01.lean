-- Prove2me | Theorems.hex_bc.hex_10.Thm_RamanujanLostNotebook_PartI_entry_1_10_1_p01
-- name    : RamanujanLostNotebook.PartI.entry_1_10_1_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:21:44.912502+00:00
-- url     : https://prove2.me/theorems/bc102da2-2353-4335-92c9-286fb3192964
-- title:
--   Cardano formula for R(q²), corrected order
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). sqrt and root 3 are principal complex roots (positive on positive real inputs); rpow of positive real quantities takes the positive real value. u=R(q). v=R(q²). omega=exp(2*pi*i/3). s3=sqrt(3). I=i. pi is the circle constant. For every real q with 0<q<1, take t=log(q) and positive real fractional powers. Cardano formula for R(q²), corrected order. With the definitions below, -3*v = u**2+omega*root 3(u**6+18*u-3*I*u*s3*(e(q)**3/(exp(t/2)*e(q**5)**3)))+omega**2*root 3(u**6+18*u+3*I*u*s3*(e(q)**3/(exp(t/2)*e(q**5)**3))). Differs from the printed source: (1.10.2), p.44, attaches omega to the positive-imaginary cube root. We swap the two conjugate terms, agreeing with the book’s own root v2 in (1.10.50), p.54. At q=0.01 the printed RHS is -4.283923888333, versus -3R(q²)=-0.47542041569724; the corrected order agrees at tested points. This is our correction; numerical agreement is evidence, not a proof. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the typed repair is supported where the printed formula fails: printed maximum scaled residual 9.999e-1 (0 agreeing decimal digits), typed maximum scaled residual 1.38e-80 (79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: (1.10.2), p.44, attaches omega to the positive-imaginary cube root. We swap the two conjugate terms, agreeing with the book’s own root v2 in (1.10.50), p.54. At q=0.01 the printed RHS is -4.283923888333, versus -3R(q²)=-0.47542041569724; the corrected order agrees at tested points. This is our correction; numerical agreement is evidence, not a proof. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the typed repair is supported where the printed formula fails: printed maximum scaled residual 9.999e-1 (0 agreeing decimal digits), typed maximum scaled residual 1.38e-80 (79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.10.1, p. 44, eq. (1.10.2).

import Mathlib
import Definitions.hex_c6.hex_95.Def_RamanujanLostNotebook_PartI_ch01_ch1CubeRoot
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_1_10_1_p01 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((-3) * (ch1R ((2 * (Real.log q : ℂ))))) = ((((ch1R ((Real.log q : ℂ))) ^ 2) + ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) * (ch1CubeRoot (((((ch1R ((Real.log q : ℂ))) ^ 6) + (18 * (ch1R ((Real.log q : ℂ))))) - ((((3 * Complex.I) * (ch1R ((Real.log q : ℂ)))) * ((Real.sqrt 3 : ℝ) : ℂ)) * (((eulerF ((q : ℂ))) ^ 3) / ((Complex.exp (((Real.log q : ℂ) / 2))) * ((eulerF (((q : ℂ) ^ 5))) ^ 3))))))))) + (((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) ^ 2) * (ch1CubeRoot (((((ch1R ((Real.log q : ℂ))) ^ 6) + (18 * (ch1R ((Real.log q : ℂ))))) + ((((3 * Complex.I) * (ch1R ((Real.log q : ℂ)))) * ((Real.sqrt 3 : ℝ) : ℂ)) * (((eulerF ((q : ℂ))) ^ 3) / ((Complex.exp (((Real.log q : ℂ) / 2))) * ((eulerF (((q : ℂ) ^ 5))) ^ 3))))))))) := by sorry
end RamanujanLostNotebook.PartI
