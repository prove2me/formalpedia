-- Prove2me | Theorems.hex_9b.hex_da.Thm_RamanujanLostNotebook_PartI_lemma_1_10_1_p01
-- name    : RamanujanLostNotebook.PartI.lemma_1_10_1_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:36.852567+00:00
-- url     : https://prove2.me/theorems/9bda1939-0ac8-4737-a8c9-6f2166759fce
-- title:
--   Conjugate radical sum, stage 9
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). sqrt and root 3 are principal complex roots (positive on positive real inputs); rpow of positive real quantities takes the positive real value. omega=exp(2*pi*i/3). I=i. pi is the circle constant. For every real q with 0<q<1, take t=log(q) and positive real fractional powers. Conjugate radical sum, stage 9. With the definitions below, sqrt(1/(rr(3*t))**6-(8+4*(e(q**3)**2/(q*e(q**15)**2))*omega)/(rr(3*t)))+sqrt(1/(rr(3*t))**6-(8+4*(e(q**3)**2/(q*e(q**15)**2))*omega**2)/(rr(3*t))) = sqrt((2/(rr(3*t))**6-16/(rr(3*t))+4*(e(q**3)**2/(q*e(q**15)**2))/(rr(3*t)))+2*sqrt((1/(rr(3*t))**6-(8+4*(e(q**3)**2/(q*e(q**15)**2))*omega)/(rr(3*t)))*(1/(rr(3*t))**6-(8+4*(e(q**3)**2/(q*e(q**15)**2))*omega**2)/(rr(3*t))))). Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 6.69e-82 (81 agreeing decimal digits), typed maximum scaled residual 6.69e-82 (81 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 6.69e-82 (81 agreeing decimal digits), typed maximum scaled residual 6.69e-82 (81 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.1, p. 45, eq. (1.10.9), plus.

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem lemma_1_10_1_p01 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ((ch1SquareRoot (((1 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - ((8 + ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) * (Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))))) / (ch1R ((3 * (Real.log q : ℂ)))))))) + (ch1SquareRoot (((1 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - ((8 + ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) * ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) ^ 2))) / (ch1R ((3 * (Real.log q : ℂ))))))))) = (ch1SquareRoot (((((2 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - (16 / (ch1R ((3 * (Real.log q : ℂ)))))) + ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) / (ch1R ((3 * (Real.log q : ℂ)))))) + (2 * (ch1SquareRoot ((((1 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - ((8 + ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) * (Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))))) / (ch1R ((3 * (Real.log q : ℂ)))))) * ((1 / ((ch1R ((3 * (Real.log q : ℂ)))) ^ 6)) - ((8 + ((4 * (((eulerF (((q : ℂ) ^ 3))) ^ 2) / ((q : ℂ) * ((eulerF (((q : ℂ) ^ 15))) ^ 2)))) * ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) ^ 2))) / (ch1R ((3 * (Real.log q : ℂ))))))))))))) := by sorry
end RamanujanLostNotebook.PartI
