-- Prove2me | Theorems.hex_be.hex_4d.Thm_RamanujanLostNotebook_PartI_entry_1_10_1_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_10_1_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:21:43.558006+00:00
-- url     : https://prove2.me/theorems/be4db966-028e-4844-84a2-0c8aac58a739
-- title:
--   Cardano formula for R(q)
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). sqrt and root 3 are principal complex roots (positive on positive real inputs); rpow of positive real quantities takes the positive real value. u=R(q). v=R(q²). omega=exp(2*pi*i/3). I=i. pi is the circle constant. For every real q with 0<q<1, take t=log(q) and positive real fractional powers. Cardano formula for R(q). With the definitions below, -3*u = 1/v**2+omega*root 3(1/v**6-18/v+3*(omega-omega**2)*e(q**2)**3/(v*q*e(q**10)**3))+omega**2*root 3(1/v**6-18/v-3*(omega-omega**2)*e(q**2)**3/(v*q*e(q**10)**3)). Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.48e-74 (73 agreeing decimal digits), typed maximum scaled residual 1.48e-74 (73 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.48e-74 (73 agreeing decimal digits), typed maximum scaled residual 1.48e-74 (73 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.10.1, p. 44, eq. (1.10.4).

import Mathlib
import Definitions.hex_c6.hex_95.Def_RamanujanLostNotebook_PartI_ch01_ch1CubeRoot
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_1_10_1_p02 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((-3) * (ch1R ((Real.log q : ℂ)))) = (((1 / ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) + ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) * (ch1CubeRoot ((((1 / ((ch1R ((2 * (Real.log q : ℂ)))) ^ 6)) - (18 / (ch1R ((2 * (Real.log q : ℂ)))))) + (((3 * ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) - ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) ^ 2))) * ((eulerF (((q : ℂ) ^ 2))) ^ 3)) / (((ch1R ((2 * (Real.log q : ℂ)))) * (q : ℂ)) * ((eulerF (((q : ℂ) ^ 10))) ^ 3)))))))) + (((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) ^ 2) * (ch1CubeRoot ((((1 / ((ch1R ((2 * (Real.log q : ℂ)))) ^ 6)) - (18 / (ch1R ((2 * (Real.log q : ℂ)))))) - (((3 * ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) - ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) ^ 2))) * ((eulerF (((q : ℂ) ^ 2))) ^ 3)) / (((ch1R ((2 * (Real.log q : ℂ)))) * (q : ℂ)) * ((eulerF (((q : ℂ) ^ 10))) ^ 3)))))))) := by sorry
end RamanujanLostNotebook.PartI
