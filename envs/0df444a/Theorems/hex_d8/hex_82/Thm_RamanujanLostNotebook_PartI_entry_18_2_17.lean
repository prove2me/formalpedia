-- Prove2me | Theorems.hex_d8.hex_82.Thm_RamanujanLostNotebook_PartI_entry_18_2_17
-- name    : RamanujanLostNotebook.PartI.entry_18_2_17
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:37:33.783847+00:00
-- url     : https://prove2.me/theorems/d882f078-18ac-41d6-b965-81514545a53c
-- title:
--   Companion phi quotient
-- statement:
--   For every complex q with |q|<1, the displayed series converge absolutely, all displayed denominators are nonzero, and φ(q³)^3/φ(q)=1-2∑_{n≥1}(n/3)q^n/(1-(-q)^n). Here φ(z)=∑_{j∈ℤ}z^(j²), ψ(z)=∑_{j≥0}z^(j(j+1)/2), f(-z)=∏_{j≥1}(1-z^j), a(z)=∑_{j,k∈ℤ}z^(j²+jk+k²), T(z)=∑_{j,k∈ℤ}z^(j²+jk+2k²), (n/p) is the Legendre symbol and χ₀,p is the principal character modulo p.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.17, p. 405, eq. (1.22); (3.52).

import Mathlib
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_18_2_17 (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi (q) ≠ 0 ∧
      thetaPhi (q ^ 3) ^ 3 / thetaPhi (q) = 1 - 2 * ∑' n : ℕ, s1 n := by sorry
end RamanujanLostNotebook.PartI
