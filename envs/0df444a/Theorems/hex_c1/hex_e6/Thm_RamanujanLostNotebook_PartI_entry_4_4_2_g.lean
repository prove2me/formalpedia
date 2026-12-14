-- Prove2me | Theorems.hex_c1.hex_e6.Thm_RamanujanLostNotebook_PartI_entry_4_4_2_g
-- name    : RamanujanLostNotebook.PartI.entry_4_4_2_g
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:47.730315+00:00
-- url     : https://prove2.me/theorems/c1e61ddf-9043-425c-ad37-c24b5ea3b70a
-- title:
--   Product-weighted G(q)²/H(q) as a Lambert series
-- statement:
--   Let G(q)=∑_{n≥0}q^{n²}/∏_{k=1}^n(1−q^k) and H(q)=∑_{n≥0}q^{n²+n}/∏_{k=1}^n(1−q^k), with empty products equal to 1. Write L_{m,i,j}(q)=∑_{n∈ℤ}q^{in}/(1−q^{mn+j}), and K_j(q,n)=q^{5n²+2jn}(1+q^{5n+j})/(1−q^{5n+j}). For complex 0<|q|<1, ∑_{n∈ℤ}K_1(q,n)=(q⁵;q⁵)_∞²G(q)²/H(q). The displayed series converges absolutely; G and H are nonzero. Differs from the printed source: The printed chapter disk includes q=0; we require q≠0 for the negative integer powers in the bilateral Lambert series. This domain restriction is ours; no value obtained by totalized division at zero is asserted. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 1.24460305557e-60; finite numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The printed chapter disk includes q=0; we require q≠0 for the negative integer powers in the bilateral Lambert series. This domain restriction is ours; no value obtained by totalized division at zero is asserted. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 1.24460305557e-60; finite numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.13).

import Mathlib
import Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_4_4_2_g (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04QuadraticLambertTerm 1 q) (eulerF (q ^ 5) ^ 2 * (rrG q ^ 2 / rrH q)) := by sorry
end RamanujanLostNotebook.PartI
