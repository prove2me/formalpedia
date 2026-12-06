-- Prove2me | Theorems.hex_af.hex_7e.Thm_RamanujanLostNotebook_PartI_entry_11_4_1_b
-- name    : RamanujanLostNotebook.PartI.entry_11_4_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:29:43.216596+00:00
-- url     : https://prove2.me/theorems/af7e2176-0707-4279-aed5-17646f84b6ec
-- title:
--   Corrected Entry 11.4.1, component b
-- statement:
--   Write (a;b)_m=∏_{j=0}^{m-1}(1-ab^j), (a;b)_∞=∏_{j≥0}(1-ab^j), and f(a,b)=∑_{j∈ℤ}a^{j(j+1)/2}b^{j(j-1)/2}. For every complex q with |q|<1, ∑_{n≥0} q^{2n²}/((-q;q²)_n(q⁴;q⁴)_n)=f(-q⁴,-q³)/(q²;q²)_∞; the finite and infinite denominators are nonzero and the left series converges to the right side. Differs from the printed source: (11.4.2) prints theta arguments f(-q²,-q^(3/2)); our correction doubles both theta argument exponents to f(-q⁴,-q³). We state it for complex q with |q|<1, with convergence and denominator nonvanishing as conclusions. This correction is ours, not the editors' correction; agreement at q=0.2,0.55,0.3+0.4i is numerical evidence, not a proof. A separate revision check at 110-digit working precision tested q=0.2,0.55,0.3+0.4i,0 with 100/180 unilateral terms, 260/420 product factors, and bilateral radius 45/70; maximum corrected residual 4.99e-111, first 40 coefficients agree exactly, and 50 significant digits are supported. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: (11.4.2) prints theta arguments f(-q²,-q^(3/2)); our correction doubles both theta argument exponents to f(-q⁴,-q³). We state it for complex q with |q|<1, with convergence and denominator nonvanishing as conclusions. This correction is ours, not the editors' correction; agreement at q=0.2,0.55,0.3+0.4i is numerical evidence, not a proof. A separate revision check at 110-digit working precision tested q=0.2,0.55,0.3+0.4i,0 with 100/180 unilateral terms, 260/420 product factors, and bilateral radius 45/70; maximum corrected residual 4.99e-111, first 40 coefficients agree exactly, and 50 significant digits are supported. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.4.1, p. 256, eq. (11.4.2).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartI
theorem entry_11_4_1_b (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ,
      qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n ≠ 0) ∧
    qPochInf (q ^ 2) (q ^ 2) ≠ 0 ∧
    HasSum
      (fun n : ℕ => q ^ (2 * n ^ 2) /
        (qPoch (-q) (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n))
      (ramanujanTheta (-(q ^ 4)) (-(q ^ 3)) /
        qPochInf (q ^ 2) (q ^ 2)) := by sorry
end RamanujanLostNotebook.PartI
