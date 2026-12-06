-- Prove2me | Theorems.hex_53.hex_bd.Thm_RamanujanLostNotebook_PartI_entry_8_4_1_b
-- name    : RamanujanLostNotebook.PartI.entry_8_4_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:03:40.773318+00:00
-- url     : https://prove2.me/theorems/53bda237-4df1-4551-a75e-dfd1010b5801
-- title:
--   Inverse-base continued fraction product
-- statement:
--   Here (a;q)_n=product_(k=0..n-1)(1-a*q^k), (a;q)_infinity=product_(k>=0)(1-a*q^k), and [t,k]_q=(q;q)_t/((q;q)_k*(q;q)_(t-k)) for integers 0<=k<=t, zero otherwise. For |q|<1 and primitive w with q nonzero, the depth-N continuants of 1+K(a_k/(1+q^(-k))), a_1=w, a_k=-1 (k>=2) have eventually nonzero denominator and their quotient tends to -w^2-w*(q;q^3)_infinity/(q^2;q^3)_infinity. Differs from the printed source: w=1 is excluded because the proof uses 1+w+w^2=0. At w=1,q=0, (8.4.2) equals 1 while (8.4.1) equals -2. This correction is ours. We also require q!=0 for the negative powers in (8.4.3); that presentation has no printed value at q=0. The independent pre-compile audit directly confirms a residual of exactly 3 for (8.4.3) at w=1 and nonzero q, and undefined negative powers at q=0; the retained formula has maximum residual 2.02e-90 at 90-digit precision, numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: w=1 is excluded because the proof uses 1+w+w^2=0. At w=1,q=0, (8.4.2) equals 1 while (8.4.1) equals -2. This correction is ours. We also require q!=0 for the negative powers in (8.4.3); that presentation has no printed value at q=0. The independent pre-compile audit directly confirms a residual of exactly 3 for (8.4.3) at w=1 and nonzero q, and undefined negative powers at q=0; the retained formula has maximum residual 2.02e-90 at 90-digit precision, numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.4.1, p. 213, eq. (8.4.3).

import Mathlib
import Definitions.hex_55.hex_b7.Def_RamanujanLostNotebook_PartI_ch08_ch08CF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_8_4_1_b (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) (hq0 : q ≠ 0) :
    (∀ᶠ N : ℕ in Filter.atTop, (ch08CF (fun k : ℕ => if k = 1 then w else -1) (fun k : ℕ => 1 + (q⁻¹) ^ k) 1 N).2 ≠ 0) ∧
    Filter.Tendsto (fun N : ℕ => let c := ch08CF (fun k : ℕ => if k = 1 then w else -1) (fun k : ℕ => 1 + (q⁻¹) ^ k) 1 N; c.1 / c.2)
      Filter.atTop (nhds (-w ^ 2 - w * qPochInf q (q ^ 3) / qPochInf (q ^ 2) (q ^ 3))) := by sorry
end RamanujanLostNotebook.PartI
