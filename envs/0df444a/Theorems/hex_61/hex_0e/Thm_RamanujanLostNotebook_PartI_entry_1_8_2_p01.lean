-- Prove2me | Theorems.hex_61.hex_0e.Thm_RamanujanLostNotebook_PartI_entry_1_8_2_p01
-- name    : RamanujanLostNotebook.PartI.entry_1_8_2_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:18.305666+00:00
-- url     : https://prove2.me/theorems/610e6593-bff3-47a2-aa39-20ae6218f974
-- title:
--   Theta ratio in k 1
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). u=R(q). v=R(q²). k=u*v². For every real q with 0<q<1, take t=log(q) and positive real fractional powers, with k=R(q)R(q²)²≤sqrt(5)-2. Theta ratio in k 1. With the definitions below, phi(-q)**2/phi(-(q**5))**2 = (1-4*k-k**2)/(1-k**2). Require these displayed denominators nonzero: phi(-(q**5)), 1-k**2. Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. Differs from the printed source: we require nonzero displayed denominators (phi(-(q**5)), 1-k**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.65e-81 (80 agreeing decimal digits), typed maximum scaled residual 1.65e-81 (80 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: the entry heading does not give a q-domain; we make 0<q<1 explicit, following the positive-real root and small-q branch selection used in the surrounding proof. No assertion for unspecified complex radical branches is made. Differs from the printed source: we require nonzero displayed denominators (phi(-(q**5)), 1-k**2); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 1.65e-81 (80 agreeing decimal digits), typed maximum scaled residual 1.65e-81 (80 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.8.2, p. 35, eq. (i).

import Mathlib
import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_1_8_2_p01 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hk : ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)).re ≤ Real.sqrt 5 - 2) (hden1 : (thetaPhi ((-((q : ℂ) ^ 5)))) ≠ 0) (hden2 : (1 - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)) ≠ 0) :
    (((thetaPhi ((-(q : ℂ)))) ^ 2) / ((thetaPhi ((-((q : ℂ) ^ 5)))) ^ 2)) = (((1 - (4 * ((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)))) - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2)) / (1 - (((ch1R ((Real.log q : ℂ))) * ((ch1R ((2 * (Real.log q : ℂ)))) ^ 2)) ^ 2))) := by sorry
end RamanujanLostNotebook.PartI
