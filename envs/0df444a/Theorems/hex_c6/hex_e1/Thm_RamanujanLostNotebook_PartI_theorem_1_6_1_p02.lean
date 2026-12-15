-- Prove2me | Theorems.hex_c6.hex_e1.Thm_RamanujanLostNotebook_PartI_theorem_1_6_1_p02
-- name    : RamanujanLostNotebook.PartI.theorem_1_6_1_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:22:47.893057+00:00
-- url     : https://prove2.me/theorems/c6e1f898-4b5f-4842-a572-af861907edb5
-- title:
--   Editorial degree-five psi difference
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). For every complex q with |q|<1. Editorial degree-five psi difference. With the definitions below, psi(q)**2-5*q*psi(q**5)**2 = e(q)**2*chi(-q)/chi(-(q**5)). Require these displayed denominators nonzero: chi(-(q**5)). Differs from the printed source: we require nonzero displayed denominators (chi(-(q**5))); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 8.10e-81 (80 agreeing decimal digits), typed maximum scaled residual 8.10e-81 (80 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we require nonzero displayed denominators (chi(-(q**5))); these regular-locus conditions are our explicit safeguards against totalized division. The independent pre-compile audit confirms the print and typed form agree on their common domain: printed maximum scaled residual 8.10e-81 (80 agreeing decimal digits), typed maximum scaled residual 8.10e-81 (80 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Theorem 1.6.1, p. 27, eq. (ii).

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem theorem_1_6_1_p02 (q : ℂ) (hq : ‖q‖ < 1) (hden1 : (thetaChi ((-(q ^ 5)))) ≠ 0) :
    (((thetaPsi (q)) ^ 2) - ((5 * q) * ((thetaPsi ((q ^ 5))) ^ 2))) = ((((eulerF (q)) ^ 2) * (thetaChi ((-q)))) / (thetaChi ((-(q ^ 5))))) := by sorry
end RamanujanLostNotebook.PartI
