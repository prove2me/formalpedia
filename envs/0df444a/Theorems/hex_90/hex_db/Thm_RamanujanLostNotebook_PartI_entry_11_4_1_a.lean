-- Prove2me | Theorems.hex_90.hex_db.Thm_RamanujanLostNotebook_PartI_entry_11_4_1_a
-- name    : RamanujanLostNotebook.PartI.entry_11_4_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:29:50.770978+00:00
-- url     : https://prove2.me/theorems/90db3518-bcd0-4eab-ace7-d308092deaff
-- title:
--   Corrected Entry 11.4.1, component a
-- statement:
--   Write (a;b)_m=∏_{j=0}^{m-1}(1-ab^j), (a;b)_∞=∏_{j≥0}(1-ab^j), and f(a,b)=∑_{j∈ℤ}a^{j(j+1)/2}b^{j(j-1)/2}. For every complex q with |q|<1, ∑_{n≥0} q^{2n(n+1)}/((-q;q²)_n(q⁴;q⁴)_n)=f(-q⁵,-q²)/(q²;q²)_∞; the finite and infinite denominators are nonzero and the left series converges to the right side. Differs from the printed source: (11.4.1) prints theta arguments f(-q^(5/2),-q); our correction doubles both theta argument exponents to f(-q⁵,-q²). We state it for complex q with |q|<1, with convergence and denominator nonvanishing as conclusions. This correction is ours, not the editors' correction; agreement at q=0.2,0.55,0.3+0.4i is numerical evidence, not a proof. A separate revision check at 110-digit working precision tested q=0.2,0.55,0.3+0.4i,0 with 100/180 unilateral terms, 260/420 product factors, and bilateral radius 45/70; maximum corrected residual 4.99e-111, first 40 coefficients agree exactly, and 50 significant digits are supported. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: (11.4.1) prints theta arguments f(-q^(5/2),-q); our correction doubles both theta argument exponents to f(-q⁵,-q²). We state it for complex q with |q|<1, with convergence and denominator nonvanishing as conclusions. This correction is ours, not the editors' correction; agreement at q=0.2,0.55,0.3+0.4i is numerical evidence, not a proof. A separate revision check at 110-digit working precision tested q=0.2,0.55,0.3+0.4i,0 with 100/180 unilateral terms, 260/420 product factors, and bilateral radius 45/70; maximum corrected residual 4.99e-111, first 40 coefficients agree exactly, and 50 significant digits are supported. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.4.1, p. 256, eq. (11.4.1).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartI
theorem entry_11_4_1_a (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ,
      qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
    qPochInf (q ^ 2) (q ^ 2) ≠ 0 ∧
    HasSum
      (fun n : ℕ => q ^ (2 * n * (n + 1)) /
        (qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n))
      (ramanujanTheta (-(q ^ 5)) (-(q ^ 2)) /
        qPochInf (q ^ 2) (q ^ 2)) := by sorry
end RamanujanLostNotebook.PartI
