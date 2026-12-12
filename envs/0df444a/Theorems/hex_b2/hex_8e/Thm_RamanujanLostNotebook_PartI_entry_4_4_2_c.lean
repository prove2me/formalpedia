-- Prove2me | Theorems.hex_b2.hex_8e.Thm_RamanujanLostNotebook_PartI_entry_4_4_2_c
-- name    : RamanujanLostNotebook.PartI.entry_4_4_2_c
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:53.227467+00:00
-- url     : https://prove2.me/theorems/b28e8b56-2956-493d-a0ad-3b8ebad9382c
-- title:
--   Product-weighted G(q)²/H(q) as a Lambert series
-- statement:
--   Let G(q)=∑_{n≥0}q^{n²}/∏_{k=1}^n(1−q^k) and H(q)=∑_{n≥0}q^{n²+n}/∏_{k=1}^n(1−q^k), with empty products equal to 1. Write L_{m,i,j}(q)=∑_{n∈ℤ}q^{in}/(1−q^{mn+j}), and K_j(q,n)=q^{5n²+2jn}(1+q^{5n+j})/(1−q^{5n+j}). For complex 0<|q|<1, L_{5,1,1}(q)=(q⁵;q⁵)_∞²G(q)²/H(q). The displayed series converges absolutely; G and H are nonzero. Differs from the printed source: The printed chapter disk includes q=0; we require q≠0 for the negative integer powers in the bilateral Lambert series. This domain restriction is ours; no value obtained by totalized division at zero is asserted. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 6.22301527786e-61; finite numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The printed chapter disk includes q=0; we require q≠0 for the negative integer powers in the bilateral Lambert series. This domain restriction is ours; no value obtained by totalized division at zero is asserted. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 6.22301527786e-61; finite numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.9).

import Mathlib
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_4_4_2_c (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04LambertTerm 5 1 1 q) (eulerF (q ^ 5) ^ 2 * (rrG q ^ 2 / rrH q)) := by sorry
end RamanujanLostNotebook.PartI
