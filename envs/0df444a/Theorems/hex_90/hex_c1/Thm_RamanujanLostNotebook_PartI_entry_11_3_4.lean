-- Prove2me | Theorems.hex_90.hex_c1.Thm_RamanujanLostNotebook_PartI_entry_11_3_4
-- name    : RamanujanLostNotebook.PartI.entry_11_3_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:29:50.914746+00:00
-- url     : https://prove2.me/theorems/90c1bff8-c6aa-4d97-9a5b-6e6342936815
-- title:
--   Rogers–Ramanujan–Slater series identity (11.3.8)
-- statement:
--   Write (a;b)_m=∏_{k=0}^{m-1}(1-ab^k) and (a;b)_∞=∏_{k≥0}(1-ab^k). G(u)=∑_{m≥0}u^{m²}/(u;u)_m, H(u)=∑_{m≥0}u^{m²+m}/(u;u)_m, phi(u)=∑_{k∈ℤ}u^{k²}, and f(a,b)=∑_{k∈ℤ}a^{k(k+1)/2}b^{k(k-1)/2}. For every complex q with |q|<1, ∑ (-q;q)_{2n} q^n/((q;q)_n(-q;q)_n)=f(-q,-q⁵)/phi(-q). All unilateral sums start at n=0, both sides converge absolutely, and all displayed denominators are nonzero. Differs from the printed source: we make the implicit analytic domain |q|<1 explicit, require absolute convergence in the conclusion via HasSum, and assert all displayed denominators are nonzero; these semantic conditions are our additions, with no change to the formula. Differs from the printed source: the book says the manuscript formula on notebook p.6 is incorrect and supplies (11.3.8) as its correction (printed p.255); we state that editorial correction. The incorrect manuscript expression is not reproduced in this chapter, so its exact change is not inferred. The independent pre-compile audit confirms numerical agreement of this printed replacement with residual ≤7.02e-79 and at least 78.15 scaled agreeing digits; the unprinted manuscript expression remains unavailable.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit analytic domain |q|<1 explicit, require absolute convergence in the conclusion via HasSum, and assert all displayed denominators are nonzero; these semantic conditions are our additions, with no change to the formula. Differs from the printed source: the book says the manuscript formula on notebook p.6 is incorrect and supplies (11.3.8) as its correction (printed p.255); we state that editorial correction. The incorrect manuscript expression is not reproduced in this chapter, so its exact change is not inferred. The independent pre-compile audit confirms numerical agreement of this printed replacement with residual ≤7.02e-79 and at least 78.15 scaled agreeing digits; the unprinted manuscript expression remains unavailable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.3.4, p. 255, eq. (11.3.8).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_11_3_4 (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q n * qPoch (-q) q n ≠ 0) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-q) q (2 * n) * q ^ n / (qPoch q q n * qPoch (-q) q n))
      (ramanujanTheta (-q) (-(q ^ 5)) / thetaPhi (-q)) := by sorry
end RamanujanLostNotebook.PartI
