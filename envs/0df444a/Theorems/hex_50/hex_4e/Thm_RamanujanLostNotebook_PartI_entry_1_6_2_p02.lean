-- Prove2me | Theorems.hex_50.hex_4e.Thm_RamanujanLostNotebook_PartI_entry_1_6_2_p02
-- name    : RamanujanLostNotebook.PartI.entry_1_6_2_p02
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:15.568652+00:00
-- url     : https://prove2.me/theorems/504e1124-4616-4623-86b0-305c62cd3fd4
-- title:
--   Degree-five psi product
-- statement:
--   Notation: ** means exponentiation; l denotes lambda. f(a,b)=sum over n in Z of a^(n(n+1)/2)*b^(n(n-1)/2); phi(z)=sum over n in Z of z^(n²); psi(z)=sum over n≥0 of z^(n(n+1)/2); e(z)=product over n≥1 of (1-z^n); chi(z)=product over n≥0 of (1+z^(2n+1)); poch(a,z)=product over n≥0 of (1-a*z^n). R(q)=q^(1/5)*poch(q,q⁵)*poch(q⁴,q⁵)/(poch(q²,q⁵)*poch(q³,q⁵)); rr(t) means R(exp(t)) with root exp(t/5). For every complex q with |q|<1. Degree-five psi product. With the definitions below, e(q)**2*e(q**5)**2 = (psi(q)**2-q*psi(q**5)**2)*(psi(q)**2-5*q*psi(q**5)**2).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.6.2, p. 28, eq. (ii).

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi

namespace RamanujanLostNotebook.PartI
theorem entry_1_6_2_p02 (q : ℂ) (hq : ‖q‖ < 1) :
    (((eulerF (q)) ^ 2) * ((eulerF ((q ^ 5))) ^ 2)) = ((((thetaPsi (q)) ^ 2) - (q * ((thetaPsi ((q ^ 5))) ^ 2))) * (((thetaPsi (q)) ^ 2) - ((5 * q) * ((thetaPsi ((q ^ 5))) ^ 2)))) := by sorry
end RamanujanLostNotebook.PartI
