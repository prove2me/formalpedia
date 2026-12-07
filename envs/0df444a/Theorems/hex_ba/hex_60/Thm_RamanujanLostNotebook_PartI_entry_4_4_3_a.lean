-- Prove2me | Theorems.hex_ba.hex_60.Thm_RamanujanLostNotebook_PartI_entry_4_4_3_a
-- name    : RamanujanLostNotebook.PartI.entry_4_4_3_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:52.0199+00:00
-- url     : https://prove2.me/theorems/ba60e5a2-9207-424b-aea1-5fe6a43c42cd
-- title:
--   C to power 1 as a Lambert quotient
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. Write L_{m,i,j}(q)=∑_{n∈ℤ}q^{in}/(1−q^{mn+j}), and K_j(q,n)=q^{5n²+2jn}(1+q^{5n+j})/(1−q^{5n+j}). For complex 0<|q|<1, C(q)^1=L_{5,1,2}(q)/L_{5,3,1}(q). Both series converge absolutely and the denominator sum is nonzero. Differs from the printed source: The printed chapter disk includes q=0; we require q≠0 for the negative integer powers in the bilateral Lambert series. This domain restriction is ours; no value obtained by totalized division at zero is asserted. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 1.24460305557e-60; finite numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The printed chapter disk includes q=0; we require q≠0 for the negative integer powers in the bilateral Lambert series. This domain restriction is ours; no value obtained by totalized division at zero is asserted. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 1.24460305557e-60; finite numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.3, p. 120, eq. (4.4.17).

import Mathlib
import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_4_4_3_a (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (ch04LambertTerm 5 1 2 q) ∧
    Summable (ch04LambertTerm 5 3 1 q) ∧
    (∑' n : ℤ, ch04LambertTerm 5 3 1 q n) ≠ 0 ∧ ch04C q ^ 1 = (∑' n : ℤ, ch04LambertTerm 5 1 2 q n) / (∑' n : ℤ, ch04LambertTerm 5 3 1 q n) := by sorry
end RamanujanLostNotebook.PartI
